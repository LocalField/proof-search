"""Describe a benchmark and check its files. No Lean needed.

    python -m proof_search.heldout_stats [path/to/heldout_v1.jsonl]

The checks: unique names, a statement that names its theorem, a goal for every entry, one Lean version, and entries that put
together again give the source text. Each failure is printed.
"""
from __future__ import annotations

import json
import re
import sys
from collections import Counter
from pathlib import Path

from proof_search.config import CORPUS
from proof_search.heldout_corpus import entry_path, read_module


def main() -> None:
    ent_f = Path(sys.argv[1]) if len(sys.argv) > 1 else CORPUS / "heldout_v1.jsonl"
    step_f = ent_f.with_name(ent_f.name.replace("heldout_", "heldout_steps_"))
    man_f = ent_f.with_name(ent_f.name.replace("heldout_", "heldout_manifest_")
                            .replace(".jsonl", ".json"))

    entries = [json.loads(l) for l in ent_f.read_text().splitlines() if l.strip()]
    steps = ([json.loads(l) for l in step_f.read_text().splitlines() if l.strip()]
             if step_f.exists() else [])
    man = json.loads(man_f.read_text()) if man_f.exists() else {}

    print(f"=== {ent_f.name} ===")
    print(f"  entries      {len(entries)}")
    print(f"  step pairs   {len(steps)}")
    print(f"  modules      {len({e['module'] for e in entries})}")
    print(f"  pin          {sorted({e['pin'] for e in entries})}")
    print(f"  mathlib      {sorted({e['mathlib_rev'] for e in entries})}")

    print("\n--- difficulty (reference-proof tactic invocations) ---")
    tiers = Counter(e["tier"] for e in entries)
    for t in ("T0_single", "T1_short", "T2_medium", "T3_long"):
        n = tiers.get(t, 0)
        print(f"  {t:12s} {n:4d}  {100*n/max(1,len(entries)):5.1f}%  "
              + "#" * int(40 * n / max(1, len(entries))))

    print("\n--- structure (a proof may carry several tags) ---")
    for tag, n in Counter(t for e in entries for t in e["structure_tags"]).most_common():
        print(f"  {tag:22s} {n:4d}  {100*n/max(1,len(entries)):5.1f}%")

    print("\n--- goal provenance ---")
    for k, n in Counter(e["goal_pp_source"] for e in entries).most_common():
        print(f"  {k:20s} {n:4d}")
    flags = Counter(f for e in entries for f in e.get("flags", []))
    print(f"  flags: {dict(flags) or '{}'}")

    print("\n--- premises cited by the reference proof ---")
    pp = [len(e["project_premises"]) for e in entries]
    uc = [len(e["used_constants"]) for e in entries]
    if pp:
        print(f"  project premises  mean={sum(pp)/len(pp):.1f}  max={max(pp)}  "
              f"zero={sum(1 for x in pp if x == 0)}")
        print(f"  all constants     mean={sum(uc)/len(uc):.1f}  max={max(uc)}")

    print("\n--- largest modules ---")
    for mod, n in Counter(e["module"] for e in entries).most_common(10):
        print(f"  {n:4d}  {mod}")

    # ------------------------------------------------------------------ lint
    findings: list[str] = []
    ids = Counter(e["id"] for e in entries)
    for k, n in ids.items():
        if n > 1:
            findings.append(f"duplicate id ({n}x): {k}")
    for e in entries:
        short = e["name"].split(".")[-1]
        if not re.search(r"\b(theorem|lemma)\b", e["statement"]):
            findings.append(f"{e['id']}: statement has no theorem/lemma keyword")
        elif short not in e["statement"]:
            findings.append(f"{e['id']}: statement does not contain `{short}`")
        if not e["goal_pp"].strip():
            findings.append(f"{e['id']}: empty goal_pp")
        if not e["reference_proof"].strip():
            findings.append(f"{e['id']}: empty reference proof")
        if re.search(r"(?<![A-Za-z_])sorry(?![A-Za-z_])", e["reference_proof"]):
            findings.append(f"{e['id']}: reference proof contains `sorry`")
        if e["n_invocations"] != len(e["tactics"]):
            findings.append(f"{e['id']}: n_invocations != len(tactics)")
    # Statement and proof together must give the source text again. This catches lost text, not a wrong place to split; a
    # wrong split shows when the statement is posed, because it does not compile. An unreadable file is a finding too.
    cache: dict[str, bytes] = {}
    for e in entries:
        f = e["file"]
        if f not in cache:
            try:
                cache[f] = read_module(entry_path(f))[0].encode()
            except Exception as exc:
                cache[f] = b""
                findings.append(f"{f}: source unreadable at {entry_path(f)} ({exc!r})")
        blob = cache[f]
        if not blob:
            continue
        seg = blob[e["byte_begin"]:e["byte_end"]].decode("utf8", "replace")
        # `split_decl` drops the `:=`; a body by equations or with `where` has none
        rp = e["reference_proof"].lstrip()
        sep = "" if rp.startswith("|") or rp.startswith("where") else ":="
        joined = "".join(
            (e["docstring"] + e["statement"] + sep + e["reference_proof"]).split())
        if "".join(seg.split()) != joined:
            findings.append(f"{e['id']}: statement+proof does not round-trip to source "
                            f"[byte {e['byte_begin']}:{e['byte_end']}]")

    by_entry = Counter(s["entry_id"] for s in steps)
    for e in entries:
        if e["n_invocations"] and by_entry.get(e["id"], 0) != e["n_invocations"]:
            findings.append(f"{e['id']}: step rows {by_entry.get(e['id'], 0)} "
                            f"!= n_invocations {e['n_invocations']}")
    if len({e["pin"] for e in entries}) > 1:
        findings.append("more than one Lean version")

    print(f"\n--- lint: {len(findings)} finding(s) ---")
    for f in findings[:40]:
        print(f"  ✗ {f}")
    if len(findings) > 40:
        print(f"  ... and {len(findings)-40} more")
    if not findings:
        print("  clean")

    v = man.get("validation", {})
    if v:
        res = [r for r in v.get("results", []) if "id" in r]
        mat = sum(1 for r in res if r.get("materialized"))
        gm = [r["goal_matches"] for r in res if r.get("goal_matches") is not None]
        leaks = [r for r in res if r.get("later_leaks")]
        selfref = [r for r in res if r.get("self_reference")
                   and (r["self_reference"].get("short_closes")
                        or r["self_reference"].get("qualified_closes"))]
        probed = sum(r.get("n_later_probed", 0) for r in res)
        print(f"\n--- sampled end-to-end validation ({len(res)} entries) ---")
        print(f"  materialized      {mat}/{len(res)}")
        print(f"  goal matches      {sum(gm)}/{len(gm)}")
        print(f"  later-decl leaks  {len(leaks)}   (probed {probed} names)")
        print(f"  self-reference    {len(selfref)}")
        for r in res:
            if r.get("error"):
                print(f"  ✗ {r['id']}: {r['error'][:120]}")
    if man.get("errors"):
        print(f"\n--- build errors ({len(man['errors'])}) ---")
        for e in man["errors"][:20]:
            print(f"  - {e[:160]}")


if __name__ == "__main__":
    main()
