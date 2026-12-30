"""Compare two runs on the same goals: the baseline and the model.

    python -m proof_search.kernel_loop.report <baseline-run> <model-run> [out.md]

Every number comes from the runs' attempts.jsonl. The number of goals is the queue as it was run: a goal that ended in an
error, or whose proof failed the check, counts as not proved.
"""
from __future__ import annotations

import json
import sys
from collections import Counter
from pathlib import Path

from proof_search.config import CORPUS, RUNS


def load(run: str) -> tuple[dict, list[dict], list[dict]]:
    d = RUNS / run
    man = json.loads((d / "manifest.json").read_text())
    rows = [json.loads(l) for l in (d / "attempts.jsonl").read_text().splitlines() if l.strip()]
    return man, [r for r in rows if not r.get("control")], [r for r in rows if r.get("control")]


def pct(a: int, b: int) -> str:
    return f"{a}/{b} ({100 * a / b:.1f}%)" if b else "0/0"


def main() -> None:
    b_id, w_id = sys.argv[1], sys.argv[2]
    out = Path(sys.argv[3]) if len(sys.argv) > 3 else RUNS / f"{w_id}-report.md"
    bm, B, Bc = load(b_id)
    wm, W, Wc = load(w_id)
    bq, wq = set(bm["queue_ids"]), set(wm["queue_ids"])
    assert bq == wq, "arms must run identical queues"
    ok = lambda r: r.get("status") == "closed_verified"  # noqa: E731
    bc = {r["entry_id"] for r in B if ok(r)}
    wc = {r["entry_id"] for r in W if ok(r)}
    # from the corpus, not the rows: a watchdog-killed goal's row carries no tier
    entries = (CORPUS / f"heldout_{wm['corpus']}.jsonl").read_text().splitlines()
    tier = {e["id"]: e["tier"] for e in (json.loads(l) for l in entries if l.strip())}
    L = []
    L += [f"# {b_id} against {w_id}", "",
          f"Runs: baseline `{b_id}`, worker `{w_id}`. Benchmark {wm['queue']}, {len(wq)} goals, "
          f"the same for both. Budget {wm['budget']}. Worker: {wm['worker'].get('served')} "
          f"({wm['worker'].get('backend')}, {wm['worker'].get('quantization')}), temperature {wm.get('temperature')}, "
          f"max_tokens {wm.get('max_tokens')}.", ""]
    L += ["## Controls", "",
          f"- baseline: {sum(1 for c in Bc if c.get('control_pass') or c.get('status') == 'achievable')}/{len(Bc)} pass",
          f"- worker: {sum(1 for c in Wc if c.get('control_pass') or c.get('status') == 'achievable')}/{len(Wc)} pass", ""]
    L += ["## Closed and gate-verified", "", "| subset | baseline | worker | union | worker only | baseline only | both |",
          "|---|---|---|---|---|---|---|"]
    for name, ids in [("all", wq)] + [(t, {i for i in wq if tier.get(i) == t}) for t in sorted({tier[i] for i in wq})]:
        n = len(ids)
        b, w = bc & ids, wc & ids
        L.append(f"| {name} | {pct(len(b), n)} | {pct(len(w), n)} | {pct(len(b | w), n)} | {len(w - b)} | {len(b - w)} | {len(b & w)} |")
    L += [""]
    for arm, R in [("baseline", B), ("worker", W)]:
        st = Counter(r["status"] for r in R)
        L.append(f"- **{arm} statuses:** " + " · ".join(f"{k} {v}" for k, v in sorted(st.items())))
    L += [""]
    # proof shapes
    WP = [r for r in W if ok(r)]
    lens = Counter(len(r["proof_path"]) for r in WP)
    single = sum(1 for r in WP if r.get("single_tactic"))
    have_rw = sum(1 for r in WP if any("refine no_implicit_lambda% (have" in t for t in r["proof_path"]))
    renamed = sum(1 for r in WP if any("bare-have" not in " ".join(x["rows"]) for x in r.get("renamed", [])
                                         if any(x["to"] == t for t in r["proof_path"])))
    L += ["## Worker proofs", "",
          f"- proof length (tactics): " + ", ".join(f"{k}: {v}" for k, v in sorted(lens.items())),
          f"- single-tactic closures: {single} of {len(WP)}",
          f"- closures using a rewritten bare `have`: {have_rw}",
          f"- closures using a rename-table row: {renamed}", ""]
    # edge classes
    cls = Counter()
    for r in W:
        cls.update(r.get("edge_classes", {}))
    tot = sum(cls.values())
    L += ["## Worker failed edges by class", "", f"total failed edges {tot}; all edges {sum(r.get('edges_total', 0) for r in W)}", ""]
    L += [f"- {k}: {v} ({100 * v / tot:.1f}%)" for k, v in cls.most_common()]
    L += ["", f"- denied proposals {sum(len(r.get('denied', [])) for r in W)} "
          f"({Counter(d['reason'] for r in W for d in r.get('denied', []))}); truncated samples "
          f"{sum(r.get('truncated_samples', 0) for r in W)}; empty proposals {sum(r.get('empty_proposals', 0) for r in W)}", ""]
    # anomalies
    L += ["## Gate rejections and errors (worker)", ""]
    for r in W:
        if r["status"] in ("closed_unsound", "error"):
            why = (r.get("axiom_verdict") or {}).get("reason") or r.get("error", "")
            last = r.get("proof_path", [])[-1:] if r.get("proof_path") else []
            L.append(f"- `{r['status']}` {r['entry_id'].split('::')[1]}: {why[:120]} {('last tactic: `' + last[0][:60] + '`') if last else ''}")
    L += ["", "## Worker closures (entry, tier, proof)", ""]
    for r in sorted(WP, key=lambda r: r["entry_id"]):
        tag = " (baseline also)" if r["entry_id"] in bc else ""
        L.append(f"- {r['entry_id'].split('::')[1]} [{tier[r['entry_id']]}]{tag}: `" + " ; ".join(t.replace(chr(10), ' ') for t in r["proof_path"])[:220] + "`")
    L += ["", "## Baseline-only closures", ""]
    for r in sorted((r for r in B if ok(r) and r["entry_id"] not in wc), key=lambda r: r["entry_id"]):
        L.append(f"- {r['entry_id'].split('::')[1]} [{tier[r['entry_id']]}]: `{' ; '.join(r['proof_path'])}`")
    secs = lambda R: sum(r.get("seconds", 0) for r in R) / 3600  # noqa: E731
    L += ["", f"Compute: baseline {secs(B):.1f} goal-hours, worker {secs(W):.1f} goal-hours (2 workers in parallel).", ""]
    out.write_text("\n".join(L))
    print("\n".join(L[:40]))
    print(f"... -> {out}")


if __name__ == "__main__":
    main()
