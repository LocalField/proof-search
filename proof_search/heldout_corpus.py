"""Make a benchmark from the theorems a Lean library has already proved.

Goals from unfinished files are often open problems, or statements that are wrong, so failing on them says nothing about a
prover. A theorem that is proved in the library is known to be provable: its own proof is the witness.

**What the prover sees.** For a target T it is the source of T's file up to T, and then T's statement. Everything after T is
missing from the input, so no later theorem can be cited, and T's own name does not exist yet. `probe_self_reference` and
`probe_later_declarations` test this on real entries. If `exact <short name>` closes a goal, the theorem restates something
already in Mathlib; such entries are kept and flagged `mathlib_reachable`.

**Difficulty.** `tier` counts the tactic calls in the reference proof. `structure_tags` records whether that proof invents
something: a `have`, `calc` or `obtain` introduces a statement that listing tactics will not guess.

**Versions.** Every entry carries the Lean version, the Mathlib commit and the hash of its source file, and `materialize`
refuses an entry whose file has changed. Results are comparable only within one version.
"""

from __future__ import annotations

import hashlib
import json
import re
import tempfile
from dataclasses import dataclass, field, asdict
from pathlib import Path
from typing import Any, Iterator

from proof_search.config import LIBRARY, PROJECT
from proof_search.lean_scan import (
    close_scopes, decl_head, open_scopes, split_decl, strip_comments_text, strip_doc,
)


def entry_path(rel: str) -> Path:
    """Source file of a benchmark entry."""
    return PROJECT / rel


IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z_][\w.']*)")
# Lean renames a private declaration to `_private.<module path>.<number>.<name>`, and the module path depends on how the file
# reached the compiler. Everything up to the number is dropped.
PRIVATE_RE = re.compile(r"^_private\.(?:[^.]+\.)*?\d+\.")


def strip_private(name: str) -> str:
    return PRIVATE_RE.sub("", name)

# Tactics that introduce an intermediate statement the prover would have to invent.
INVENTION_TACTICS = ("have ", "calc", "obtain ", "suffices ", "let ", "set ")


# ---------------------------------------------------------------------------- entries

@dataclass
class HeldoutEntry:
    id: str
    module: str
    name: str
    kind: str
    file: str
    line_begin: int
    line_end: int
    byte_begin: int
    byte_end: int

    statement: str
    reference_proof: str
    docstring: str
    goal_pp: str = ""
    goal_pp_source: str = "none"

    n_invocations: int = 0
    tactics: list[str] = field(default_factory=list)
    used_constants: list[str] = field(default_factory=list)
    project_premises: list[str] = field(default_factory=list)
    proof_lines: int = 0
    proof_chars: int = 0
    tier: str = ""
    structure_tags: list[str] = field(default_factory=list)

    imports: list[str] = field(default_factory=list)
    context: str = ""            # the prefix's namespace/open/variable commands
    guard: dict = field(default_factory=dict)
    flags: list[str] = field(default_factory=list)

    pin: str = ""
    mathlib_rev: str = ""
    file_sha256: str = ""


def tier_of(n_inv: int) -> str:
    if n_inv <= 1:
        return "T0_single"
    if n_inv <= 4:
        return "T1_short"
    if n_inv <= 12:
        return "T2_medium"
    return "T3_long"


def structure_tags_of(proof: str) -> list[str]:
    tags = []
    body = " " + proof.replace("\n", " \n ")
    for t in INVENTION_TACTICS:
        if f" {t}" in body:
            tags.append("invents:" + t.strip())
    if proof.lstrip().startswith("by"):
        tags.append("tactic_mode")
    else:
        tags.append("term_mode")
    if "induction" in proof or "rcases" in proof or "cases" in proof:
        tags.append("case_split")
    return tags


# ---------------------------------------------------------------------- source access

def module_of(path: Path) -> str:
    return ".".join(path.relative_to(PROJECT).with_suffix("").parts)


def read_module(path: Path) -> tuple[str, list[str], str]:
    """`(body, imports, sha256)`. Import lines are blanked, NOT deleted, so byte offsets
    and line numbers still line up with the file on disk."""
    raw = path.read_text(errors="replace")
    sha = hashlib.sha256(raw.encode()).hexdigest()
    lines = raw.splitlines()
    imports = [m.group(1) for l in lines if (m := IMPORT_RE.match(l))]
    body = "\n".join("" if IMPORT_RE.match(l) else l for l in lines) + "\n"
    return body, imports, sha


# ------------------------------------------------------------------------- extraction

def _primary_name(new_constants: list[str], short: str) -> str | None:
    """The declaration's own name, among all the constants it introduced (a proof also adds helpers such as `.proof_1`)."""
    for c in new_constants:
        clean = PRIVATE_RE.sub("", c)
        # `short` can itself contain a dot (`theorem Foo.bar`)
        if clean.split(".")[-1] == short or clean.endswith("." + short) or clean == short:
            return clean
    return PRIVATE_RE.sub("", new_constants[0]) if new_constants else None


def process_module(server: Any, path: Path, pin: str, mathlib_rev: str) -> tuple[
        list[HeldoutEntry], list[dict], list[str]]:
    """One Lean pass over a module. Returns (entries, step_pairs, errors)."""
    body, imports, sha = read_module(path)
    bb = body.encode()
    module = module_of(path)
    errors: list[str] = []

    with tempfile.TemporaryDirectory() as td:
        invf = f"{td}/inv.json"
        res = server.run("frontend.process", {
            "file": body, "invocations": invf,
            "readHeader": False, "inheritEnv": False, "newConstants": True,
        })
        if "error" in res:
            return [], [], [f"{module}: frontend.process failed: {str(res)[:200]}"]
        data = json.load(open(invf))

    entries: list[HeldoutEntry] = []
    steps: list[dict] = []
    context: list[str] = []       # namespace/open/variable/... seen so far, in order

    for u, d in zip(res["units"], data["units"]):
        msgs = u.get("messages", [])
        if any(str(m.get("severity", "")).lower().startswith("err") for m in msgs):
            errors.append(f"{module}: elaboration error in unit at byte {u['boundary'][0]}")
            continue

        b0, b1 = u["boundary"]
        seg = bb[b0:b1].decode("utf8", "replace")

        new_constants = u.get("newConstants") or []
        if not new_constants:
            # Prose, or a command such as `namespace`, `open`, `variable`. `materialize` repeats those commands, because the
            # environment carries definitions but not open namespaces or section variables.
            bare = strip_comments_text(seg).strip()
            if bare:
                context.append(seg.strip())
            continue
        doc, decl = strip_doc(seg)
        head = decl_head(decl)
        if not head:
            # It declared a constant, so a real declaration was lost: record it.
            first = next((s for s in decl.splitlines() if s.strip()), "")[:70]
            errors.append(f"{module}: unparsed declaration head at byte {b0}: "
                          f"{new_constants[:1]} | {first}")
            continue
        kind, short = head
        if kind not in ("theorem", "lemma"):
            continue                      # definitions are not goals

        name = _primary_name(new_constants, short)
        if not name:
            continue

        sp = split_decl(decl)
        if not sp:
            errors.append(f"{module}.{short}: no top-level `:=` (where-style?); skipped")
            continue
        statement, proof = sp
        if not proof.strip():
            continue
        if re.search(r"(?<![A-Za-z_])sorry(?![A-Za-z_])", proof):
            continue                      # not proved

        invs = d.get("invocations") or []
        consts: list[str] = []
        for inv in invs:
            consts.extend(inv.get("usedConstants", []))
        # dedupe, order-stable
        consts = list(dict.fromkeys(PRIVATE_RE.sub("", c) for c in consts))

        entry = HeldoutEntry(
            id=f"{module}::{name}",
            module=module, name=name, kind=kind,
            file=str(path.relative_to(PROJECT)),
            line_begin=bb[:b0].count(b"\n") + 1,
            line_end=bb[:b1].count(b"\n") + 1,
            byte_begin=b0, byte_end=b1,
            statement=statement, reference_proof=proof, docstring=doc,
            # In a tactic proof, the first recorded step starts from the theorem's own goal, so the goal comes for free. In a
            # term proof the first recorded step belongs to a nested `by`, so its goal is an inner one; those entries are
            # posed one by one instead. `--validate-sample` compares the two ways on a sample.
            goal_pp=invs[0]["goalBefore"] if (invs and proof.lstrip().startswith("by")) else "",
            goal_pp_source=("first_invocation"
                            if (invs and proof.lstrip().startswith("by")) else "none"),
            n_invocations=len(invs),
            tactics=[i["tactic"] for i in invs],
            used_constants=consts,
            proof_lines=len(proof.splitlines()),
            proof_chars=len(proof),
            tier=tier_of(len(invs)),
            structure_tags=structure_tags_of(proof),
            imports=imports, context="\n".join(context),
            pin=pin, mathlib_rev=mathlib_rev, file_sha256=sha,
        )
        entries.append(entry)

        for k, inv in enumerate(invs):
            steps.append({
                "entry_id": entry.id, "module": module, "name": name,
                "step": k, "n_steps": len(invs),
                "goal_before": inv["goalBefore"], "goal_after": inv["goalAfter"],
                "tactic": inv["tactic"],
                "used_constants": [PRIVATE_RE.sub("", c) for c in inv.get("usedConstants", [])],
                "pin": pin, "mathlib_rev": mathlib_rev,
            })

    return entries, steps, errors


# --------------------------------------------------------------------- materialization

ATTRIBUTE_RE = re.compile(r"^\s*attribute\b")


def distil_context(context: str) -> str:
    """The commands before the target that set its scope, without those that change the environment.

    When a statement is posed, everything before it has already been run. What the environment does not carry has to be said
    again: open namespaces, section variables, options. An `attribute` command must not be: Lean refuses to set a local
    attribute on an inherited declaration, or to make something irreducible twice. A library with its own `notation`, `macro`,
    `syntax` or `initialize` commands would need them filtered here for the same reason.
    """
    out, skip = [], False
    for line in context.splitlines():
        if ATTRIBUTE_RE.match(line):
            skip = True
            continue
        if skip and line[:1].isspace() and line.strip():
            continue                       # continuation line of the dropped command
        skip = False
        out.append(line)
    return "\n".join(out)


LOCAL_INST_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|unsafe|partial)[ \t]+)*local[ \t]+instance[ \t]+(?:\(priority[^)]*\)[ \t]+)?([^\s:({\[]+)",
    re.M)


def local_instances_in_scope(prefix: str) -> list[str]:
    """Names of the `local instance`s declared in `prefix` whose scope is still open at its end.

    Two gaps: a scope that is closed and opened again under the same name is miscounted, and an instance without a name is not
    found.
    """
    clean = strip_comments_text(prefix)
    final = open_scopes(prefix)
    names = []
    for m in LOCAL_INST_RE.finditer(clean):
        at = open_scopes(prefix[: m.start()])
        if final[: len(at)] == at:
            names.append(m.group(1))
    return names


class SourceDrift(RuntimeError):
    """The file changed since the benchmark was made, so the entry's byte range no longer means anything."""


def materialize(server: Any, entry: HeldoutEntry | dict, check_sha: bool = True):
    """The entry's goal, as a live Pantograph state.

    First `frontend.process` runs everything before the target, with the environment kept. Then `load_sorry` poses the
    statement alone, inside the same namespaces and variables. Posing the whole file with `load_sorry` does not work: it
    prints and re-reads every command, and some proofs that compile do not survive that.

    Use a new server for each entry, and close it: the first step changes the server's environment.
    """
    e = entry if isinstance(entry, dict) else asdict(entry)
    path = entry_path(e["file"])
    body, _imports, sha = read_module(path)
    if check_sha and sha != e["file_sha256"]:
        raise SourceDrift(f"{e['file']}: sha256 {sha[:12]} != corpus {e['file_sha256'][:12]}")

    prefix = body.encode()[: e["byte_begin"]].decode("utf8", "replace")
    stack = open_scopes(prefix)
    res = server.run("frontend.process", {
        "file": prefix + close_scopes(stack),
        "readHeader": False, "inheritEnv": True, "newConstants": False,
    })
    if "error" in res:
        raise RuntimeError(f"{e['id']}: prefix failed to load: {str(res)[:200]}")

    ctx = distil_context(e.get("context") or "")
    # A `local instance` ends with its scope, so it is given again as an attribute.
    replay = "".join(f"attribute [local instance] {n}\n" for n in local_instances_in_scope(prefix))
    src = f"{ctx}\n{replay}{e['statement']} := by sorry\n{close_scopes(open_scopes(ctx))}"
    targets = server.load_sorry(src)
    if not targets:
        raise RuntimeError(f"{e['id']}: statement produced no goal")
    return targets[-1].goal_state


# Lean names can contain letters such as `ε`.
QUALIFIED_RE = re.compile(r"[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*)+")


def conclusion(goal_pp: str) -> str:
    """What a goal claims (its `⊢` part), normalised so that two printings of the same goal compare equal.

    They can differ in how hypotheses are grouped, in line breaks, and in how much of a name is printed, so only the last part
    of each name is kept. The comparison still notices a goal that claims something else.
    """
    if "⊢" not in goal_pp:
        return ""
    body = " ".join(goal_pp.split("⊢", 1)[1].split())
    return QUALIFIED_RE.sub(lambda m: m.group(0).split(".")[-1], body)


def probe_self_reference(server: Any, state: Any, name: str) -> dict:
    """Can the goal be closed by citing the target's own name? The full name must not work. If the short one does, the
    statement is already in Mathlib under that name."""
    out = {"qualified_closes": False, "short_closes": False}
    for key, expr in (("qualified_closes", name), ("short_closes", name.split(".")[-1])):
        try:
            server.goal_tactic(state, f"exact {expr}")
            out[key] = True
        except Exception:
            pass
    return out


def probe_later_declarations(server: Any, state: Any, later: list[str]) -> list[str]:
    """Names declared after the target that close it anyway. Must be empty."""
    leaks = []
    for nm in later:
        for expr in dict.fromkeys([nm, nm.split(".")[-1]]):
            try:
                server.goal_tactic(state, f"exact {expr}")
                leaks.append(expr)
            except Exception:
                pass
    return leaks


def iter_modules(subdir: str = LIBRARY) -> Iterator[Path]:
    yield from sorted((PROJECT / subdir).rglob("*.lean"))


# ------------------------------------------------------------------ closure verification

def closure_source(entry: HeldoutEntry | dict, proof: str) -> str:
    """A Lean file that proves the target with `proof` and prints its axioms.

    It is built from the source before the target, not by importing the target's module. The import would bring the original
    theorem back, `exact?` could then prove the goal by citing it, and the axiom check would call that clean.
    """
    e = entry if isinstance(entry, dict) else asdict(entry)
    path = entry_path(e["file"])
    raw = path.read_text(errors="replace")
    header = "\n".join(l for l in raw.splitlines() if IMPORT_RE.match(l))
    body, _imports, _sha = read_module(path)
    prefix = body.encode()[: e["byte_begin"]].decode("utf8", "replace")
    tail = close_scopes(open_scopes(prefix))
    # `proof` is the whole right-hand side, `by` included. A `where` body and a body by equations take no `:=`.
    p = proof.lstrip()
    sep = " " if p.startswith("where") else "\n  " if p.startswith("|") else " := "
    return (f"{header}\n{prefix}{e['statement']}{sep}{proof.strip()}\n{tail}\n"
            f"#print axioms {e['name']}\n")


def verify_heldout_closure(entry: HeldoutEntry | dict, proof: str,
                           timeout: int = 900) -> dict:
    """Compile a proof of the target and read its axioms. No verdict in the output counts as unsound."""
    import subprocess
    from proof_search.axiom_check import ALLOWED_AXIOMS, AX_LINE, NO_AX, SORRY_AX

    e = entry if isinstance(entry, dict) else asdict(entry)
    src = closure_source(e, proof)
    with tempfile.TemporaryDirectory() as td:
        f = Path(td) / "HeldoutCheck.lean"
        f.write_text(src)
        proc = subprocess.run(["lake", "env", "lean", str(f)], cwd=PROJECT,
                              capture_output=True, text=True, timeout=timeout)
    out = proc.stdout + "\n" + proc.stderr

    axioms = None
    for m in AX_LINE.finditer(out):
        if strip_private(m.group(1)) == e["name"]:
            axioms = [a.strip() for a in m.group(2).split(",") if a.strip()]
    for m in NO_AX.finditer(out):
        if strip_private(m.group(1)) == e["name"]:
            axioms = []
    if axioms is None:
        return {"sound": False, "axioms": [], "reason":
                "no `#print axioms` verdict — the proof did not compile; "
                "absence of a verdict is not a pass",
                "stderr": out[-600:]}
    if SORRY_AX in axioms:
        return {"sound": False, "axioms": axioms, "reason": "depends on sorryAx"}
    extra = set(axioms) - ALLOWED_AXIOMS
    if extra:
        return {"sound": False, "axioms": axioms,
                "reason": f"axioms outside the accepted set: {sorted(extra)}"}
    return {"sound": True, "axioms": axioms, "reason": ""}
