"""The driver. Start it with `launch.sh <run-id> <arguments>`, which adds the lock and the memory limits.

  achievability   is every entry of the benchmark provable here? Pose it, and put its own proof through the check
  controls        only the controls
  search          the controls, then the benchmark; a failed control voids the run

`search` refuses to start if an entry in the queue is neither known to be provable nor listed as excluded, with a reason, in
`heldout_exclusions_<name>.json`.
"""
from __future__ import annotations

import argparse
import json
import os
import random
import sys
import time
import urllib.request
from pathlib import Path

from proof_search.kernel_loop.common import CORPUS, RUNS, Run, run_tasks

FIXED_CONTROLS = [
    {"name": "two_step_nat", "statement": "∀ n : ℕ, n + 0 = n", "expect": "close"},
    {"name": "false_real", "statement": "∀ x : ℝ, x ^ 2 > 0", "expect": "open"},
]
CONTROL_SEED = 20261210
QUEUE_SEED = 20260808


def load_jsonl(p: Path) -> list[dict]:
    return [json.loads(l) for l in p.read_text().splitlines() if l.strip()]


def worker_identity(arm: str) -> dict:
    if arm != "model":
        return {"arm": arm}
    from proof_search.bfs_tactic_generator import (
        BFS_BACKEND, BFS_MODEL, OLLAMA_HOST, VLLM_HOST, VLLM_MODEL,
    )
    if BFS_BACKEND == "vllm":
        import hashlib
        mdir = Path(os.environ.get("MODEL_DIR", "models/BFS-Prover-V2-7B"))
        ident = {"arm": arm, "backend": "vllm", "served": VLLM_MODEL, "model_dir": str(mdir),
                 "quantization": os.environ.get("QUANT", "bitsandbytes"),
                 "ranking": "cumulative token logprob (the score BFS-Prover-V2 describes)"}
        try:
            ident["config_sha256"] = hashlib.sha256((mdir / "config.json").read_bytes()).hexdigest()[:16]
            ident["weights"] = sorted((p.name, p.stat().st_size) for p in mdir.glob("*.safetensors"))
            import vllm  # noqa: F401
            ident["vllm"] = vllm.__version__
            with urllib.request.urlopen(f"{VLLM_HOST}/v1/models", timeout=15) as r:
                ident["server_models"] = [m["id"] for m in json.load(r)["data"]]
        except Exception as exc:  # noqa: BLE001
            ident["identity_error"] = str(exc)[:200]
        return ident
    try:
        with urllib.request.urlopen(f"{OLLAMA_HOST}/api/tags", timeout=15) as r:
            tags = json.load(r)["models"]
        m = next((t for t in tags if t["name"] == BFS_MODEL), None)
        return {"arm": arm, "model": BFS_MODEL, "digest": (m or {}).get("digest"),
                "quant": ((m or {}).get("details") or {}).get("quantization_level")}
    except Exception as exc:  # noqa: BLE001
        return {"arm": arm, "model": BFS_MODEL, "identity_error": str(exc)}


def budget_of(a) -> dict:
    return {"max_nodes": a.max_nodes, "max_depth": a.max_depth, "n_samples": a.n_samples}


# --------------------------------------------------------------------------- modes
def mode_achievability(a) -> str:
    entries = load_jsonl(CORPUS / f"heldout_{a.corpus}.jsonl")
    if a.limit:
        entries = entries[: a.limit]
    by_mod: dict[str, list[dict]] = {}
    for e in entries:
        by_mod.setdefault(e["module"], []).append(e)
    if a.ids:                      # a partial rerun: writes no benchmark file
        want = set(Path(a.ids).read_text().split()) if Path(a.ids).exists() else set(a.ids.split(","))
        entries = [e for e in entries if e["id"] in want]
        if len(entries) != len(want):
            sys.exit(f"refusing: ids not in corpus {a.corpus}: {sorted(want - {e['id'] for e in entries})}")
    tasks = []
    for e in entries:
        later = [x["name"] for x in by_mod[e["module"]] if x["byte_begin"] > e["byte_begin"]]
        tasks.append((e["id"], {"entry": e, "later": later}))
    # Two phases, because one number of workers does not fit every module: a few need more than 5 GB for each entry, most
    # stay under 1 GB.
    heavy = {m for m in a.heavy_modules.split(",") if m}
    unknown = heavy - set(by_mod)
    if unknown:
        sys.exit(f"refusing: --heavy-modules not in corpus {a.corpus}: {sorted(unknown)}")
    phases = [([t for t in tasks if t[1]["entry"]["module"] not in heavy], a.workers),
              ([t for t in tasks if t[1]["entry"]["module"] in heavy], a.heavy_workers)]
    run = Run(a.run_id, {"mode": "achievability", "queue": f"corpus {a.corpus} ({len(tasks)})",
                         "arm": "-", "budget": "-", "workers": a.workers,
                         "heavy_modules": sorted(heavy), "heavy_workers": a.heavy_workers}, len(tasks))
    results: list[dict] = []

    def on_result(tid, payload, rec):
        rec.setdefault("entry_id", tid)
        results.append(rec)
        run.record(rec)
        if rec["status"] == "error":
            run.event("ALERT", "error", entry=tid, error=rec.get("error"))

    for phase, workers in phases:
        run_tasks(run, phase, "proof_search.kernel_loop.goal_worker:achievability", workers, on_result)
    if not a.limit and not a.ids and len(results) == len(entries):
        order = {e["id"]: i for i, e in enumerate(entries)}
        results.sort(key=lambda r: order.get(r["entry_id"], 1 << 30))
        out = CORPUS / f"heldout_achievability_{a.corpus}.jsonl"
        out.write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in results))
        ok = [r for r in results if r["status"] == "achievable" and not r.get("flags")]
        rng = random.Random(CONTROL_SEED)
        picked = []
        for tier in sorted({r["tier"] for r in ok}):
            pool = sorted((r["entry_id"] for r in ok if r["tier"] == tier))
            picked += rng.sample(pool, min(3, len(pool)))
        (CORPUS / f"heldout_controls_{a.corpus}.json").write_text(json.dumps(
            {"corpus": a.corpus, "seed": CONTROL_SEED, "rule": "3 per tier, achievable, unflagged",
             "ids": picked, "picked_by_run": a.run_id}, indent=2))
        run.event("INFO", "achievability_written", path=str(out), n=len(results),
                  achievable=sum(r["status"] == "achievable" for r in results), controls=picked)
    run.finish("DONE")
    return "DONE"


def _run_controls(run: Run, a, which: str) -> bool:
    tasks = [(f"control:{c['name']}", {**c, "arm": a.arm, "budget": budget_of(a),
                                        "temperature": a.temperature,
                                        "concurrent_samples": a.concurrent_samples,
                                        "max_tokens": a.max_tokens})
             for c in FIXED_CONTROLS]
    ach_tasks = []
    if which == "full":
        cfile = CORPUS / f"heldout_controls_{a.corpus}.json"
        ids = set(json.loads(cfile.read_text())["ids"])
        entries = {e["id"]: e for e in load_jsonl(CORPUS / f"heldout_{a.corpus}.jsonl")}
        for i in sorted(ids):
            e = entries[i]
            later = [x["name"] for x in entries.values()
                     if x["module"] == e["module"] and x["byte_begin"] > e["byte_begin"]]
            ach_tasks.append((f"control:ach:{i}", {"entry": e, "later": later}))
    passed = True

    def on_fixed(tid, payload, rec):
        nonlocal passed
        ok = bool(rec.get("control_pass"))
        run.controls[payload["name"]] = "pass" if ok else f"FAIL ({rec.get('status')})"
        rec["control"] = payload["name"]
        run.record(rec, is_control=True)
        if not ok:
            passed = False
            run.event("ALERT", "control_failed", control=payload["name"], status=rec.get("status"),
                      error=rec.get("error"))

    def on_ach(tid, payload, rec):
        nonlocal passed
        ok = rec.get("status") == "achievable"
        run.controls[tid.split(":")[-1][-40:]] = "pass" if ok else "FAIL"
        rec["control"] = tid
        run.record(rec, is_control=True)
        if not ok:
            passed = False
            run.event("ALERT", "control_failed", control=tid, status=rec.get("status"),
                      error=rec.get("materialize_error") or (rec.get("gate") or {}).get("reason"))

    run_tasks(run, tasks, "proof_search.kernel_loop.goal_worker:fixed_control", a.workers, on_fixed)
    if ach_tasks:
        run_tasks(run, ach_tasks, "proof_search.kernel_loop.goal_worker:achievability", a.workers, on_ach)
    return passed


def mode_controls(a) -> str:
    run = Run(a.run_id, {"mode": "controls", "queue": a.controls, "arm": a.arm,
                         "budget": budget_of(a), "workers": a.workers,
                         "worker": worker_identity(a.arm),
                         "concurrent_samples": a.concurrent_samples}, 0)
    ok = _run_controls(run, a, a.controls)
    state = "DONE" if ok else "VOID"
    run.finish(state)
    return state


def mode_search(a) -> str:
    entries = load_jsonl(CORPUS / f"heldout_{a.corpus}.jsonl")
    tiers = set(a.tiers.split(",")) if a.tiers else None
    queue = [e for e in entries if tiers is None or e["tier"] in tiers]
    random.Random(QUEUE_SEED).shuffle(queue)
    if a.ids:
        want = set(Path(a.ids).read_text().split()) if Path(a.ids).exists() else set(a.ids.split(","))
        queue = [e for e in queue if e["id"] in want]
    if a.limit:
        queue = queue[: a.limit]

    # Every entry in the queue is known to be provable, or excluded with a reason.
    ach_f = CORPUS / f"heldout_achievability_{a.corpus}.jsonl"
    exc_f = CORPUS / f"heldout_exclusions_{a.corpus}.json"
    if not ach_f.exists():
        sys.exit(f"refusing: {ach_f} missing: run `achievability` first")
    ach = {r["entry_id"]: r for r in load_jsonl(ach_f)}
    excl = json.loads(exc_f.read_text())["exclusions"] if exc_f.exists() else {}
    unverified = [e["id"] for e in queue
                  if ach.get(e["id"], {}).get("status") != "achievable" and e["id"] not in excl]
    if unverified:
        sys.exit(f"refusing: {len(unverified)} queued entries are neither achievable nor "
                 f"excluded, e.g. {unverified[:3]}")
    excluded = [e["id"] for e in queue if e["id"] in excl]
    queue = [e for e in queue if e["id"] not in excl]

    run = Run(a.run_id, {"mode": "search", "corpus": a.corpus, "queue": f"corpus {a.corpus} tiers={a.tiers} ({len(queue)})",
                         "arm": a.arm, "budget": budget_of(a), "workers": a.workers,
                         "worker": worker_identity(a.arm), "temperature": a.temperature,
                         "max_tokens": a.max_tokens,
                         "concurrent_samples": a.concurrent_samples,
                         "excluded_registered": excluded, "queue_seed": QUEUE_SEED,
                         "queue_ids": [e["id"] for e in queue]}, len(queue))
    if a.controls != "none":
        if not _run_controls(run, a, a.controls):
            run.event("ALERT", "run_void", reason="a control failed; the queue was not run")
            run.finish("VOID")
            return "VOID"
    tasks = [(e["id"], {"entry": e, "arm": a.arm, "budget": budget_of(a),
                        "temperature": a.temperature, "concurrent_samples": a.concurrent_samples,
                        "max_tokens": a.max_tokens, "flags": ach.get(e["id"], {}).get("flags", []), "corpus": a.corpus})
             for e in queue]

    def on_result(tid, payload, rec):
        rec.setdefault("entry_id", tid)
        run.record(rec)
        st = rec.get("status")
        if st == "error":
            run.event("ALERT", "error", entry=tid, error=rec.get("error"))
        elif st == "closed_unsound":
            run.event("ALERT", "closed_unsound", entry=tid, reason=(rec.get("axiom_verdict") or {}).get("reason"))
        elif st == "closed_verified":
            run.event(a.done_level, "closed_verified", entry=tid, path=rec.get("proof_path"))

    run_tasks(run, tasks, "proof_search.kernel_loop.goal_worker:search_corpus_goal", a.workers, on_result)
    run.finish("DONE")
    return "DONE"


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["achievability", "controls", "search"])
    ap.add_argument("--run-id", required=True)
    ap.add_argument("--corpus", default="v1")
    ap.add_argument("--tiers", default="")
    ap.add_argument("--arm", choices=["baseline", "model"], default="baseline")
    ap.add_argument("--controls", choices=["fixed", "full", "none"], default="full")
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--ids", default="", help="restrict the queue to these entry ids (file or comma list); "
                    "to rerun goals that ended in an error")
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--heavy-modules", default="", help="achievability: comma list of modules run last, "
                    "at --heavy-workers")
    ap.add_argument("--heavy-workers", type=int, default=2)
    ap.add_argument("--max-nodes", type=int, default=60)
    ap.add_argument("--max-depth", type=int, default=8)
    ap.add_argument("--n-samples", type=int, default=12)
    ap.add_argument("--temperature", type=float, default=0.8)
    ap.add_argument("--concurrent-samples", action="store_true")
    ap.add_argument("--max-tokens", type=int, default=512,
                    help="per-sample cap; samples cut by it are dropped and counted")
    ap.add_argument("--done-level", default="INFO", choices=["INFO", "DONE"],
                    help="level of the event written for each proved goal")
    a = ap.parse_args()
    if os.environ.get("KL_UNDER_LOCK") != "1":
        sys.exit("refusing: start this through launch.sh, which adds the lock and the memory limits")
    RUNS.mkdir(parents=True, exist_ok=True)
    state = {"achievability": mode_achievability, "controls": mode_controls,
             "search": mode_search}[a.mode](a)
    print(f"run {a.run_id}: {state}", flush=True)
    sys.exit(0 if state == "DONE" else 3)


if __name__ == "__main__":
    main()
