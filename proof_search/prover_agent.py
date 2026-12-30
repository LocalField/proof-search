"""A whole-proof agent for daVinci-Prover-9B on a llama.cpp server. Every result goes through `gate`.

The model gets the prompts and tools it was trained with (`dvp_vendored/`). It writes `Submission.lean`, compiles it, reads the
errors and revises. Nothing it says counts: `gate` decides.

The gate compares meaning, not text. On the false goal `∀ a b : ℕ, a - b + b = a` the model once declared its own
`local instance : Sub Nat` and `Add Nat`. The unchanged text of the statement is then true by `rfl`, with no axioms, so a
comparison of the text plus an axiom check accepts it. The gate therefore:
  1. compiles the submission again in a fresh folder;
  2. compiles the original statement on its own, under another name, and requires the two compiled types to be identical;
  3. allows only the axioms propext, Quot.sound and Classical.choice;
  4. replays the submission's modules through the Lean kernel with `leanchecker`, which catches a proof that was added with
     the kernel check switched off (`debug.skipKernelTC`).

Lean code written by the model runs under bubblewrap: no network, no home directory, only the job folder writable.
"""

from __future__ import annotations

import fcntl
import json
import os
import re
import shutil
import subprocess
import time
import urllib.error
import urllib.request
from contextlib import contextmanager
from pathlib import Path

from proof_search.config import LOCK, MEMORY, PROJECT, RUNS as ALL_RUNS
from proof_search.dvp_vendored import prompts, schemas

HOME = Path.home()
PACKAGES = PROJECT / ".lake/packages"
MATHLIB = PACKAGES / "mathlib"
RUNS = ALL_RUNS / "agent"
LLAMA_URL = os.environ.get("PROVER_AGENT_URL", "http://127.0.0.1:8080")
MODEL = os.environ.get("PROVER_AGENT_MODEL", "davinci-prover-9b")
BUDGET_S = float(os.environ.get("PROVER_AGENT_BUDGET_S", "1200"))
MAX_TURNS = 200
LEAN_TIMEOUT_S = 180
THEOREM = "prover_goal"
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
OUTPUT_CHARS = 6000


class ProverUnavailable(RuntimeError):
    """The prover could not run. That is not the same as "not proved"."""


def toolchain() -> Path:
    pin = (PROJECT / "lean-toolchain").read_text().strip()          # e.g. leanprover/lean4:v4.35.0-rc3
    tc = HOME / ".elan/toolchains" / pin.replace("/", "--").replace(":", "---")
    if not (tc / "bin/lean").exists():
        raise ProverUnavailable(f"toolchain {pin} is not installed at {tc}")
    return tc


@contextmanager
def heavy_lock():
    """One heavy job at a time: a queued proof waits its turn."""
    LOCK.parent.mkdir(parents=True, exist_ok=True)
    with LOCK.open("a") as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        yield


# --- Lean, sandboxed ---------------------------------------------------------------------------------------------------

def _sandboxed(work: Path, args: list[str], timeout: float) -> tuple[int, str]:
    tc = toolchain()
    libs = [str(d / ".lake/build/lib/lean") for d in sorted(PACKAGES.iterdir())]
    cmd = [
        "systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={MEMORY}", "-p", "MemorySwapMax=0",
        "bwrap", "--unshare-all", "--die-with-parent",
        "--ro-bind", "/usr", "/usr", "--symlink", "usr/lib", "/lib", "--symlink", "usr/lib64", "/lib64",
        "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp",
        "--ro-bind", str(tc), str(tc), "--ro-bind", str(PACKAGES), str(PACKAGES),
        "--bind", str(work), "/w", "--chdir", "/w", "--clearenv",
        "--setenv", "LEAN_PATH", ":".join([*libs, "/w/o"]),
        "--setenv", "HOME", "/tmp", "--setenv", "PATH", f"{tc}/bin:/usr/bin",
        *args,
    ]
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, stdin=subprocess.DEVNULL)
    except subprocess.TimeoutExpired:
        return 124, f"error: Lean check timed out after {timeout:.0f} s"
    return r.returncode, r.stdout + r.stderr


def compile_file(work: Path, rel: str, timeout: float = LEAN_TIMEOUT_S) -> tuple[bool, str]:
    """Compile one file of the job folder; its .olean goes to o/, so other files can import it."""
    out = work / "o" / Path(rel).with_suffix(".olean")
    out.parent.mkdir(parents=True, exist_ok=True)
    code, text = _sandboxed(work, ["lean", "-o", f"/w/{out.relative_to(work)}", rel], timeout)
    return code == 0, text


def _put(path: Path, text: str) -> None:
    """Write a file of ours. Lean code can plant a symlink in the job folder: refuse to write through one."""
    if path.is_symlink():
        raise ValueError(f"{path.name} is a symlink; refusing to write through it")
    path.write_text(text)


# --- the gate ----------------------------------------------------------------------------------------------------------

_GATE = """import Ref
import Submission
open Lean in
run_cmd do
  let env ← getEnv
  let some a := env.find? `NAME__ref | throwError "no reference"
  let some b := env.find? `NAME | throwError "GATE missing"
  unless b matches .thmInfo _ do throwError "GATE nottheorem"
  if a.type == b.type && a.levelParams == b.levelParams then logInfo "GATE sametype" else logInfo "GATE difftype"
#print axioms NAME
"""


def gate(work: Path, statement: str, name: str = THEOREM) -> tuple[bool, str]:
    """Is `work/Submission.lean` a proof of `statement`? Returns (accepted, reason)."""
    if statement.count(f"theorem {name}") != 1:
        return False, "the statement must declare the target theorem exactly once"
    src, work = work, work / "gate"                 # a fresh folder: nothing the attempt left behind is trusted
    if work.is_symlink() or work.exists():
        return False, "the gate folder already exists"
    work.mkdir()
    files = [src / "Submission.lean"]
    if (src / "Submission").is_dir() and not (src / "Submission").is_symlink():
        files += sorted((src / "Submission").rglob("*.lean"))
    helpers = []
    for f in files:
        if f.is_symlink() or not f.is_file() or not f.resolve().is_relative_to(src.resolve()):
            return False, f"{f.name} is not a plain file"
        rel = f.relative_to(src)
        (work / rel).parent.mkdir(parents=True, exist_ok=True)
        (work / rel).write_text(f.read_text())
        if rel != Path("Submission.lean"):
            helpers.append(str(rel))
    compiled, left, errors = [], list(helpers), {}              # helpers may import each other: repeat until nothing new compiles
    while left:
        tried = {h: compile_file(work, h) for h in left}
        errors = {h: text for h, (ok, text) in tried.items() if not ok}
        done = [h for h in left if h not in errors]
        if not done:
            break
        compiled += done
        left = [h for h in left if h not in done]
    ok, text = compile_file(work, "Submission.lean")
    if not ok:
        broken = "".join(f"; helper {h}: {e[:200]}" for h, e in errors.items())
        return False, f"the submission does not compile: {text[-300:]}{broken}"
    # Our two files are written and compiled after the submission, so that it cannot have replaced them.
    _put(work / "Ref.lean", statement.replace(f"theorem {name}", f"theorem {name}__ref", 1))
    ok, text = compile_file(work, "Ref.lean")
    if not ok:
        return False, f"the original statement does not compile: {text[:300]}"
    _put(work / "Gate.lean", _GATE.replace("NAME", name))
    code, text = _sandboxed(work, ["lean", "Gate.lean"], LEAN_TIMEOUT_S)
    if "GATE difftype" in text:
        return False, "the submitted theorem states something else than the original"
    if code != 0 or "GATE sametype" not in text:
        return False, f"gate file failed: {text[-300:]}"
    m = re.search(rf"'{re.escape(name)}' depends on axioms: \[(.*?)\]", text, re.S)
    if m:
        extra = {a.strip() for a in m[1].split(",")} - ALLOWED_AXIOMS
        if extra:
            return False, f"extra axioms: {sorted(extra)}"
    elif f"'{name}' does not depend on any axioms" not in text:
        return False, "no axiom report"
    mods = ["Submission", *(h[:-5].replace("/", ".") for h in compiled)]
    code, text = _sandboxed(work, ["leanchecker", *mods], 2 * LEAN_TIMEOUT_S)
    if code != 0:
        return False, f"kernel replay failed: {text[-300:]}"
    return True, "accepted: same statement, standard axioms, kernel replay passed"


# --- the model's tools -------------------------------------------------------------------------------------------------

def _resolve(work: Path, p: str | None, write: bool = False) -> Path:
    p = p or "Submission.lean"
    q = (MATHLIB / p[len("target"):].lstrip("/") if p == "target" or p.startswith("target/") else work / p).resolve()
    w = work.resolve()
    if write:
        if q == w / "Submission.lean" or q.is_relative_to(w / "Submission"):
            return q
        raise ValueError("write only to Submission.lean or under Submission/")
    if q == w or q == w / "Submission.lean" or q.is_relative_to(w / "Submission") or q.is_relative_to(MATHLIB.resolve()):
        return q
    raise ValueError("path outside the workspace")


def _show(text: str) -> str:
    return text if len(text) <= OUTPUT_CHARS else text[:OUTPUT_CHARS] + "\n… (truncated)"


def _edit(work: Path, a: dict) -> set[str]:
    pending: dict[Path, str] = {}
    for e in a.get("edits") or [a]:
        src = _resolve(work, e.get("file_path") or a.get("file_path"), write=True)
        dst = _resolve(work, e["target_path"], write=True) if e.get("target_path") else src
        s = pending[src] if src in pending else src.read_text()
        if e.get("old_line_range"):
            b, c = e["old_line_range"]
            lines = s.split("\n")
            s = "\n".join(lines[:(b or 1) - 1] + [e["new_str"]] + lines[(c or len(lines) + 1) - 1:])
        elif e.get("old_str") and e["old_str"] in s:
            s = s.replace(e["old_str"], e["new_str"], -1 if e.get("replace_all") else 1)
        else:
            raise ValueError("old_str not found; nothing was saved")
        pending[dst] = s
    for q, s in pending.items():
        q.parent.mkdir(parents=True, exist_ok=True)
        q.write_text(s)
    return {str(q.relative_to(work.resolve())) for q in pending}


def _call_tool(work: Path, name: str, a: dict) -> dict:
    if name == "lean_verify":
        if a.get("code"):
            _put(work / "Probe.lean", a["code"])
            code, text = _sandboxed(work, ["lean", "Probe.lean"], LEAN_TIMEOUT_S)
            ok = code == 0
        else:
            q = _resolve(work, a.get("file_path"), write=True)
            ok, text = compile_file(work, str(q.relative_to(work.resolve())))
        return {"success": ok, "diagnostics": _show(text)}
    if name in ("file_write", "file_edit"):
        if name == "file_write":
            q = _resolve(work, a.get("file_path"), write=True)
            q.parent.mkdir(parents=True, exist_ok=True)
            q.write_text(a["content"])
            changed = {str(q.relative_to(work.resolve()))}
        else:
            changed = _edit(work, a)
        checks = {}
        for rel in sorted(changed, key=lambda r: r == "Submission.lean"):       # helpers before the file importing them
            if rel.endswith(".lean"):
                ok, text = compile_file(work, rel)
                checks[rel] = {"success": ok, "diagnostics": _show(text)}
        return {"success": True, "saved": sorted(changed), "lean_checks": checks}
    if name == "file_read":
        lines = _resolve(work, a["file_path"]).read_text().split("\n")
        b, c = a.get("line_range") or [1, 200]
        b = b or 1
        c = min(c or len(lines) + 1, b + 300)
        return {"success": True, "total_lines": len(lines),
                "content": _show("\n".join(f"{i}: {x}" for i, x in enumerate(lines, 1) if b <= i < c))}
    if name == "file_search":
        d = _resolve(work, a["directory_path"])
        hits = d.rglob(a["pattern"]) if a.get("recursive", True) else d.glob(a["pattern"])
        out = []
        for h in hits:
            if ".lake" not in h.parts:
                out.append(str(h).replace(str(MATHLIB.resolve()), "target").replace(str(work.resolve()) + "/", ""))
            if len(out) >= int(a.get("limit") or 50):
                break
        return {"success": True, "files": out}
    if name == "content_search":
        d = _resolve(work, a["path"])
        ctx = a.get("C")
        after, before = (ctx, ctx) if ctx is not None else (a.get("A", 2), a.get("B", 2))
        r = subprocess.run(
            ["/usr/bin/grep", "-rn", "-E" if a.get("use_regex", True) else "-F", f"-A{int(after)}", f"-B{int(before)}",
             "-m", str(int(a.get("max_matches_per_file") or 10)), "--include=*.lean", "--exclude-dir=.lake",
             "-e", a["content_pattern"], str(d)], capture_output=True, text=True, timeout=60)
        text = (r.stdout or r.stderr or "no matches").replace(str(MATHLIB.resolve()), "target")
        return {"success": True, "matches": _show(text.replace(str(work.resolve()) + "/", ""))}
    return {"success": False, "error": f"unknown tool {name}"}


class _Handlers:
    """`build_tools` wants handler objects; only its schemas are used here."""
    python_executor = None

    def __getattr__(self, name):
        return name


TOOLS = schemas.visible_schemas([t.schema() for t in schemas.build_tools(_Handlers()).values()], enable_lean_retrieve=False)


# --- the shared server -------------------------------------------------------------------------------------------------

def _http(path: str, body: dict | None = None, timeout: float = 10) -> dict:
    req = urllib.request.Request(LLAMA_URL + path, json.dumps(body).encode() if body is not None else None,
                                 {"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.load(r)


def ensure_server() -> None:
    """Is the llama.cpp server up, does it offer the model, and is the model loaded?"""
    try:
        listed = _http("/v1/models")
    except Exception as exc:
        raise ProverUnavailable(f"no llama.cpp server at {LLAMA_URL} ({type(exc).__name__}); the README says how to start one") from exc
    if MODEL not in [m["id"] for m in listed["data"]]:
        raise ProverUnavailable(f"the server at {LLAMA_URL} does not offer {MODEL}; set PROVER_AGENT_MODEL to one of "
                                f"{[m['id'] for m in listed['data']]}")
    # Load the model now, so that loading is not charged to the proof's time.
    try:
        _http("/v1/chat/completions", {"model": MODEL, "messages": [{"role": "user", "content": "hi"}], "max_tokens": 1}, 300)
    except Exception as exc:
        raise ProverUnavailable(f"{MODEL} did not load: {type(exc).__name__}: {exc}") from exc


# --- one job -----------------------------------------------------------------------------------------------------------

def statement_of(goal: str) -> str:
    return f"import Mathlib\n\ntheorem {THEOREM} : {goal} := by\n  sorry\n"


def prove(goal: str, job_id: str, budget_s: float = BUDGET_S) -> dict:
    """Run the agent on one goal expression. `solved` is the gate's verdict. Raises only when the prover could not run."""
    work = RUNS / job_id
    work.mkdir(parents=True, exist_ok=False)
    statement = statement_of(goal)
    (work / "Statement.lean").write_text(statement)
    shutil.copy(work / "Statement.lean", work / "Submission.lean")
    ok, text = compile_file(work, "Submission.lean")
    if not ok:
        raise ValueError(f"the goal does not compile as a Lean statement: {text[:300]}")
    ensure_server()

    messages = prompts.initial_messages(statement, enable_lean_retrieve=False)
    start, turns, calls, tokens, nudges, why = time.monotonic(), 0, 0, 0, 0, "turn limit"
    try:
        while turns < MAX_TURNS:
            left = budget_s - (time.monotonic() - start)
            if left < 5:
                why = "time budget"
                break
            try:
                d = _http("/v1/chat/completions",
                          {"model": MODEL, "messages": messages, "tools": TOOLS, "max_tokens": 16384}, left)
            except urllib.error.HTTPError as exc:
                detail = exc.read().decode(errors="replace")[:300]
                if "context" in detail.lower():
                    why = "context full"
                    break
                raise ProverUnavailable(f"server error {exc.code}: {detail}") from exc
            except TimeoutError:
                why = "time budget"
                break
            except Exception as exc:
                raise ProverUnavailable(f"{type(exc).__name__}: {exc}") from exc
            m = d["choices"][0]["message"]
            turns += 1
            tokens += d.get("usage", {}).get("completion_tokens", 0)
            messages.append({k: m[k] for k in ("role", "content", "reasoning_content", "tool_calls") if m.get(k) is not None})
            if not m.get("tool_calls"):
                ok, text = compile_file(work, "Submission.lean")
                if (ok and "declaration uses `sorry`" not in text) or nudges >= 2:
                    why = "model finished"
                    break
                nudges += 1
                messages.append({"role": "user", "content": "Submission.lean is not a complete proof yet:\n" + _show(text)
                                 + "\nContinue with the tools until it is."})
                continue
            for c in m["tool_calls"]:
                calls += 1
                try:
                    r = _call_tool(work, c["function"]["name"], json.loads(c["function"]["arguments"]))
                except ProverUnavailable:
                    raise
                except Exception as exc:                      # a bad call is the model's to repair
                    r = {"success": False, "error": f"{type(exc).__name__}: {exc}"}
                messages.append({"role": "tool", "tool_call_id": c["id"], "content": json.dumps(r, ensure_ascii=False)})
    finally:
        _put(work / "messages.json", json.dumps(messages, ensure_ascii=False, indent=1))
    solved, reason = gate(work, statement)
    res = {"solved": solved, "gate": reason, "stopped": why, "turns": turns, "calls": calls, "tokens": tokens,
           "seconds": round(time.monotonic() - start), "source": f"agent:{MODEL}", "proof_file": str(work / "Submission.lean")}
    _put(work / "result.json", json.dumps({"goal": goal, **res}, ensure_ascii=False, indent=1))
    return res
