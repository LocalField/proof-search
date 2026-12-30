"""Run folder, event log, STATUS.md, heartbeat, and the pool of workers with its watchdog.

Every goal runs in its own process. When a worker shows no progress for STALE_S seconds, its whole process tree is killed. A
worker that dies without a result is recorded as `error`, never dropped: the number of goals is fixed when the queue is made.
"""
from __future__ import annotations

import importlib
import json
import os
import re
import subprocess
import threading
import time
import traceback
from collections import Counter
from pathlib import Path

from proof_search.config import CORPUS, PROJECT, RUNS  # noqa: F401

STALE_S = 600          # no progress for 10 min = hung (one gate compile is ~13 s)
HEARTBEAT_S = 60

# Classes of failed steps; the first match wins.
CLASSES = [
    ("unknown_ident", r"unknown identifier|unknown constant|Unknown identifier|Unknown constant|unknown tactic"),
    ("no_match", r"unification|does not match|Type mismatch|type mismatch|failed to unify"),
    ("made_no_progress", r"made no progress|no progress|could not close the goal|failed to find"),
    ("no_ext_theorem", r"No applicable extensionality"),
    ("elab_error", r"elaborat|invalid field|Invalid field|synthesize|instance"),
    ("parse_error", r"parseError|unexpected end of input|expected token|unexpected token"),
    ("internal_exception", r"internal exception"),
    ("rewrite_failed", r"rewrite. failed|Did not find an occurrence"),
    ("unsolved_goals", r"unsolved goals"),
    ("invalid_projection", r"Invalid projection"),
]


def classify(err: str) -> str:
    for name, pat in CLASSES:
        if re.search(pat, err):
            return name
    return "other"


def now() -> str:
    return time.strftime("%Y-%m-%dT%H:%M:%S%z")


def git_head(path: Path) -> str:
    try:
        h = subprocess.run(["git", "-C", str(path), "rev-parse", "--short", "HEAD"],
                           capture_output=True, text=True, timeout=10).stdout.strip()
        dirty = subprocess.run(["git", "-C", str(path), "status", "--porcelain"],
                               capture_output=True, text=True, timeout=30).stdout
        n = len([l for l in dirty.splitlines() if l.strip()])
        return f"{h}{'+' + str(n) + ' dirty' if n else ''}"
    except Exception as exc:  # noqa: BLE001
        return f"unknown ({exc})"


def scope_memory() -> tuple[float | None, float | None]:
    """(current GB, peak GB) of this process's control group."""
    try:
        rel = Path("/proc/self/cgroup").read_text().strip().split("::")[-1]
        base = Path("/sys/fs/cgroup") / rel.lstrip("/")
        cur = int((base / "memory.current").read_text()) / 2**30
        peak_f = base / "memory.peak"
        peak = int(peak_f.read_text()) / 2**30 if peak_f.exists() else None
        return round(cur, 2), (round(peak, 2) if peak is not None else None)
    except Exception:  # noqa: BLE001
        return None, None


class Run:
    def __init__(self, run_id: str, manifest: dict, n_total: int):
        self.id = run_id
        self.dir = RUNS / run_id
        self.tmp = self.dir / "tmp"
        self.tmp.mkdir(parents=True, exist_ok=True)
        self.manifest = {
            **manifest,
            "run_id": run_id, "started": now(), "pid": os.getpid(),
            "monitor_model": os.environ.get("KL_MONITOR_MODEL", "unknown"),
            "under_lock": os.environ.get("KL_UNDER_LOCK") == "1",
            "git": {"project": git_head(PROJECT), "proof_search": git_head(Path(__file__).parent)},
            "stale_s": STALE_S,
        }
        (self.dir / "manifest.json").write_text(json.dumps(self.manifest, indent=2, ensure_ascii=False))
        self._ev = open(self.dir / "events.jsonl", "a")
        self._at = open(self.dir / "attempts.jsonl", "a")
        self._lock = threading.Lock()
        self.n_total = n_total
        self.n_done = 0
        self.active = 0
        self.state = "RUNNING"
        self.status = Counter()
        self.classes = Counter()
        self.edges = 0
        self.denied = 0
        self.renamed = 0
        self.empty = 0
        self.flagged_closed = 0
        self.controls: dict[str, str] = {}
        self.alerts: list[str] = []
        self.t0 = time.time()
        self.stopped = False
        self.event("INFO", "run_start", n_total=n_total, mode=manifest.get("mode"))
        self._hb = threading.Thread(target=self._heartbeat, daemon=True)
        self._hb.start()

    # ------------------------------------------------------------------ events
    def event(self, level: str, kind: str, **kw) -> None:
        row = {"ts": now(), "level": level, "kind": kind, **kw}
        with self._lock:
            self._ev.write(json.dumps(row, ensure_ascii=False) + "\n")
            self._ev.flush()
            if level == "ALERT":
                self.alerts.append(f"{row['ts']} {kind}: " + ", ".join(f"{k}={str(v)[:80]}" for k, v in kw.items()))
        if level == "ALERT":
            self.write_status()

    def record(self, rec: dict, is_control: bool = False) -> None:
        with self._lock:
            self._at.write(json.dumps(rec, ensure_ascii=False) + "\n")
            self._at.flush()
            if not is_control:
                self.n_done += 1
                self.status[rec.get("status", "?")] += 1
                for c, n in rec.get("edge_classes", {}).items():
                    self.classes[c] += n
                self.edges += rec.get("edges_total", 0)
                self.denied += len(rec.get("denied", []))
                self.renamed += len(rec.get("renamed", []))
                self.empty += rec.get("empty_proposals", 0)
                if rec.get("status") == "closed_verified" and rec.get("flags"):
                    self.flagged_closed += 1
            n = self.n_done
        if not is_control and n == 20:
            el = (time.time() - self.t0) / 3600
            self.event("MILESTONE", "first_20", hours=round(el, 3),
                       projected_hours=round(el * self.n_total / 20, 1), status=dict(self.status))
        self.write_status()

    # ------------------------------------------------------------------ status
    def write_status(self) -> None:
        el = max(1e-9, (time.time() - self.t0) / 3600)
        cur, peak = scope_memory()
        cls_total = sum(self.classes.values()) or 1
        lines = [
            f"# Run `{self.id}`",
            "",
            f"- **state:** {self.state} · updated {now()} · pid {os.getpid()} · monitor model {self.manifest['monitor_model']}",
            f"- **mode:** {self.manifest.get('mode')} · queue {self.manifest.get('queue')} · arm {self.manifest.get('arm')} · budget {self.manifest.get('budget')} · workers {self.manifest.get('workers')}",
            f"- **goals:** {self.n_done}/{self.n_total} done · {self.active} active · elapsed {el:.2f} h · {self.n_done / el:.1f} goals/h",
            f"- **status:** " + (" · ".join(f"{k} {v}" for k, v in sorted(self.status.items())) or "—"),
            f"- **controls:** " + (" · ".join(f"{k} {v}" for k, v in self.controls.items()) or "—"),
            f"- **edges:** {self.edges} ({self.edges / el:.0f}/h) · denied {self.denied} · renamed {self.renamed} · empty proposals {self.empty} · closed while flagged {self.flagged_closed}",
            f"- **failed-edge classes:** " + (" · ".join(f"{k} {v} ({100 * v / cls_total:.0f}%)" for k, v in self.classes.most_common()) or "—"),
            f"- **memory (scope):** current {cur} GB · peak {peak} GB",
            "",
            "## Last alerts",
            *(f"- {a}" for a in self.alerts[-5:]),
            *([] if self.alerts else ["- none"]),
            "",
        ]
        tmp = self.dir / "STATUS.md.tmp"
        tmp.write_text("\n".join(lines))
        os.replace(tmp, self.dir / "STATUS.md")

    def _heartbeat(self) -> None:
        while self.state == "RUNNING":
            (self.dir / "heartbeat").write_text(f"{now()} {self.n_done}/{self.n_total} active={self.active}\n")
            time.sleep(HEARTBEAT_S)

    def finish(self, state: str) -> None:
        self.state = state
        (self.dir / "heartbeat").write_text(f"{now()} {state}\n")
        self.event("END", "run_end", state=state, n_done=self.n_done, n_total=self.n_total,
                   status=dict(self.status))
        self.write_status()


# ---------------------------------------------------------------------- watchdog pool
def _kill_tree(pid: int) -> None:
    import psutil
    try:
        root = psutil.Process(pid)
    except psutil.NoSuchProcess:
        return
    procs = root.children(recursive=True) + [root]
    for p in procs:
        try:
            p.kill()
        except psutil.NoSuchProcess:
            pass
    psutil.wait_procs(procs, timeout=15)


def _child_entry(target: str, payload: dict, prog: str, res: str) -> None:
    progress = Path(prog)

    def touch(note: str | None = None) -> None:
        if note is None:
            progress.touch()
        else:                       # what is in flight, so a watchdog kill can name it
            progress.write_text(note[:2000])

    try:
        mod_name, fn_name = target.split(":")
        fn = getattr(importlib.import_module(mod_name), fn_name)
        rec = fn(payload, touch)
    except Exception as exc:  # noqa: BLE001 — infrastructure: recorded as `error`
        rec = {"status": "error", "error": f"{type(exc).__name__}: {str(exc)[:300]}",
               "traceback": traceback.format_exc()[-1500:]}
    tmp = Path(res + ".tmp")
    tmp.write_text(json.dumps(rec, ensure_ascii=False))
    os.replace(tmp, res)


def run_tasks(run: Run, tasks: list[tuple[str, dict]], target: str, workers: int,
              on_result, stale_s: int = STALE_S) -> None:
    """Run `target(payload, touch)` once per task in its own child process, `workers` at a time."""
    import multiprocessing as mp
    ctx = mp.get_context("spawn")
    pending = list(tasks)
    active: dict[str, tuple] = {}
    safe = lambda s: re.sub(r"[^\w.-]", "_", s)[:150]  # noqa: E731
    while pending or active:
        while pending and len(active) < workers and not run.stopped:
            tid, payload = pending.pop(0)
            prog = run.tmp / f"{safe(tid)}.progress"
            res = run.tmp / f"{safe(tid)}.result.json"
            for f in (prog, res):
                f.unlink(missing_ok=True)
            prog.touch()
            p = ctx.Process(target=_child_entry, args=(target, payload, str(prog), str(res)))
            p.start()
            active[tid] = (p, prog, res, time.time(), payload, False)
            run.active = len(active)
        if run.stopped and not active:
            break
        time.sleep(2)
        for tid, (p, prog, res, t0, payload, killed) in list(active.items()):
            if p.is_alive():
                try:
                    idle = time.time() - prog.stat().st_mtime
                except FileNotFoundError:
                    idle = 0
                if idle > stale_s:
                    _kill_tree(p.pid)
                    p.join(15)
                    active[tid] = (p, prog, res, t0, payload, True)
                    killed = True
                else:
                    continue
            p.join()
            try:
                in_flight = prog.read_text()
            except FileNotFoundError:
                in_flight = ""
            if res.exists():
                rec = json.loads(res.read_text())
            else:
                why = (f"watchdog kill: no progress for > {stale_s} s" if killed
                       else "SIGKILL from outside the driver (OOM?)" if p.exitcode == -9
                       else f"child exited {p.exitcode} without a result")
                rec = {"status": "error", "error": why, "exitcode": p.exitcode,
                       "in_flight": in_flight}
            rec.setdefault("seconds", round(time.time() - t0, 1))
            for f in (prog, res):
                f.unlink(missing_ok=True)
            del active[tid]
            run.active = len(active)
            on_result(tid, payload, rec)
