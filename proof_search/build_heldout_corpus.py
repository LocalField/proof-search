"""Make a benchmark from a library's proved theorems.

    PROOF_SEARCH_PROJECT=... PROOF_SEARCH_LIBRARY=SpectralArithmetic python -m proof_search.build_heldout_corpus

Writes into the data folder:
  corpus/heldout_<name>.jsonl            one entry for each proved theorem
  corpus/heldout_steps_<name>.jsonl      one row for each tactic call: goal, tactic, goal after, constants used
  corpus/heldout_manifest_<name>.json    counts, versions, results per module, every error

Lean reads each module once, with that module's own imports. The goals of tactic proofs come out of that pass; those of term
proofs are posed one by one afterwards. `--validate-sample N` then poses N entries from scratch and compares. A module that
does not compile is recorded under `errors`. The library itself is only read.
"""
from __future__ import annotations

import argparse
import json
import random
import time
from collections import Counter
from dataclasses import asdict
from pathlib import Path

from pantograph.server import Server
from pantograph.utils import get_lean_path

from proof_search.config import CORPUS as OUT, LIBRARY
from proof_search.heldout_corpus import (
    PROJECT, HeldoutEntry, conclusion, iter_modules, materialize, module_of,
    probe_later_declarations, probe_self_reference, process_module, read_module,
)

def mathlib_rev() -> str:
    man = json.loads((PROJECT / "lake-manifest.json").read_text())
    for p in man["packages"]:
        if p["name"] == "mathlib":
            return p.get("rev", "")[:12]
    return ""


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--subdir", default=LIBRARY, help="the library's folder inside the project")
    ap.add_argument("--limit", type=int, default=0, help="first N modules only")
    ap.add_argument("--validate-sample", type=int, default=24,
                    help="materialise this many random entries end-to-end and check them")
    ap.add_argument("--no-fill-term-goals", action="store_true",
                    help="leave term-mode entries without a goal instead of materialising")
    ap.add_argument("--resume", action="store_true",
                    help="reload entries from the existing JSONL; redo fills + validation only")
    ap.add_argument("--seed", type=int, default=20260808)
    ap.add_argument("--suffix", default="v1")
    args = ap.parse_args()

    if not args.subdir:
        ap.error("name the library: --subdir, or PROOF_SEARCH_LIBRARY")
    OUT.mkdir(parents=True, exist_ok=True)
    pin = (PROJECT / "lean-toolchain").read_text().strip()
    rev = mathlib_rev()
    lp = get_lean_path(str(PROJECT)).decode().strip()
    print(f"pin={pin}  mathlib={rev}\n", flush=True)

    modules = list(iter_modules(args.subdir))
    if args.limit:
        modules = modules[: args.limit]

    all_entries: list[HeldoutEntry] = []
    all_steps: list[dict] = []
    errors: list[str] = []
    per_module: dict[str, dict] = {}
    t_start = time.time()

    if args.resume:
        # Reading the library is the slow part and always gives the same result, so keep it and redo the rest.
        src = OUT / f"heldout_{args.suffix}.jsonl"
        all_entries = [HeldoutEntry(**json.loads(l))
                       for l in src.read_text().splitlines() if l.strip()]
        step_src = OUT / f"heldout_steps_{args.suffix}.jsonl"
        all_steps = [json.loads(l) for l in step_src.read_text().splitlines() if l.strip()]
        reset = 0
        for e in all_entries:                  # recomputed below; clear stale verdicts
            e.guard, e.flags = {}, []
            # the goal recorded for a term proof belongs to a nested `by`
            if (e.goal_pp_source == "first_invocation"
                    and not e.reference_proof.lstrip().startswith("by")):
                e.goal_pp, e.goal_pp_source = "", "none"
                reset += 1
        if reset:
            print(f"[resume] reset {reset} term-mode entries to re-materialise", flush=True)
        print(f"[resume] {len(all_entries)} entries, {len(all_steps)} steps from {src}",
              flush=True)
        modules = []

    for path in modules:
        mod = module_of(path)
        _body, imports, _sha = read_module(path)
        t0 = time.time()
        try:
            # `with`, because a server that is only dropped keeps its process running
            with Server(imports=imports or ["Init"], project_path=str(PROJECT),
                        lean_path=lp, timeout=1800) as srv:
                entries, steps, errs = process_module(srv, path, pin, rev)
            errors.extend(errs)

            all_entries.extend(entries)
            all_steps.extend(steps)
            dt = time.time() - t0
            n_goal = sum(1 for e in entries if e.goal_pp)
            per_module[mod] = {
                "entries": len(entries), "steps": len(steps), "errors": len(errs),
                "with_goal": n_goal, "seconds": round(dt, 1), "imports": imports,
            }
            print(f"  {mod:48s} entries={len(entries):3d} steps={len(steps):4d} "
                  f"goal={n_goal:3d} err={len(errs):2d} {dt:5.1f}s", flush=True)
        except Exception as exc:
            errors.append(f"{mod}: MODULE FAILED: {type(exc).__name__}: {str(exc)[:200]}")
            per_module[mod] = {"entries": 0, "steps": 0, "errors": 1,
                               "seconds": round(time.time() - t0, 1)}
            print(f"  {mod:48s} MODULE FAILED: {type(exc).__name__}: {str(exc)[:120]}",
                  flush=True)

    # Save before the two slow steps, so that an interruption does not lose the first one.
    ent_f = OUT / f"heldout_{args.suffix}.jsonl"
    step_f = OUT / f"heldout_steps_{args.suffix}.jsonl"
    man_f = OUT / f"heldout_manifest_{args.suffix}.json"

    def write_entries() -> None:
        ent_f.write_text("".join(json.dumps(asdict(e), ensure_ascii=False) + "\n"
                                 for e in all_entries))

    if not args.resume:
        write_entries()
        step_f.write_text("".join(json.dumps(s, ensure_ascii=False) + "\n"
                                  for s in all_steps))
        print(f"\n[checkpoint] {len(all_entries)} entries, {len(all_steps)} steps written",
              flush=True)

    # ---- goals of term proofs, posed one by one ----
    todo = [e for e in all_entries if e.goal_pp_source == "none"]
    if todo and not args.no_fill_term_goals:
        print(f"\n--- filling goals for {len(todo)} term-mode entries ---", flush=True)
        filled = 0
        for e in todo:
            path = PROJECT / (e.module.replace(".", "/") + ".lean")
            try:
                with Server(imports=e.imports or ["Init"], project_path=str(PROJECT),
                            lean_path=lp, timeout=1800) as srv:
                    e.goal_pp = str(materialize(srv, e))
                    e.goal_pp_source = "materialized"
                    filled += 1
            except Exception as exc:
                errors.append(f"{e.id}: term-goal fill failed: "
                              f"{type(exc).__name__}: {str(exc)[:160]}")
        print(f"    filled {filled}/{len(todo)}", flush=True)

    write_entries()
    print(f"\n[checkpoint] {len(all_entries)} entries with goals -> {ent_f}", flush=True)

    # ---- check a sample from scratch ----
    #   1. the statement compiles and gives one goal;
    #   2. that goal claims the same as the recorded one;
    #   3. neither the target's own name nor anything declared after it closes the goal.
    validation: dict = {"requested": args.validate_sample, "checked": 0, "results": []}
    if args.validate_sample and all_entries:
        rng = random.Random(args.seed)
        # Drawn from groups, because the cases most likely to go wrong are rare: proofs that open with `have`, and term
        # proofs.
        strata: dict[str, list] = {}
        for e in all_entries:
            key = ("term" if e.goal_pp_source == "none"
                   else "invents" if any(t.startswith("invents:") for t in e.structure_tags)
                   else e.tier)
            strata.setdefault(key, []).append(e)
        sample, per = [], max(1, args.validate_sample // max(1, len(strata)))
        for key in sorted(strata):
            sample.extend(rng.sample(strata[key], min(per, len(strata[key]))))
        pool = [e for e in all_entries if e not in sample]
        if len(sample) < args.validate_sample and pool:
            sample.extend(rng.sample(pool, min(args.validate_sample - len(sample), len(pool))))
        print(f"\nstrata: { {k: len(v) for k, v in sorted(strata.items())} }", flush=True)
        by_mod: dict[str, list[HeldoutEntry]] = {}
        for e in sample:
            by_mod.setdefault(e.module, []).append(e)
        print(f"\n--- validating {len(sample)} entries across {len(by_mod)} modules ---",
              flush=True)
        idx = {e.module: [x for x in all_entries if x.module == e.module] for e in sample}

        for mod, group in by_mod.items():
            path = PROJECT / (mod.replace(".", "/") + ".lean")
            _b, imports, _s = read_module(path)
            for e in group:
                r = {"id": e.id, "materialized": False, "goal_matches": None,
                     "self_reference": None, "later_leaks": None, "error": ""}
                try:
                    with Server(imports=imports or ["Init"], project_path=str(PROJECT),
                                lean_path=lp, timeout=1800) as srv:
                        gs = materialize(srv, e)
                        r["materialized"] = True
                        if e.goal_pp:
                            r["goal_matches"] = conclusion(str(gs)) == conclusion(e.goal_pp)
                        g = probe_self_reference(srv, gs, e.name)
                        e.guard = g
                        r["self_reference"] = g
                        if g["short_closes"] or g["qualified_closes"]:
                            e.flags.append("mathlib_reachable")
                        later = [x.name for x in idx[mod] if x.byte_begin > e.byte_begin]
                        r["later_leaks"] = probe_later_declarations(srv, gs, later)
                        r["n_later_probed"] = len(later)
                except Exception as exc:
                    r["error"] = f"{type(exc).__name__}: {str(exc)[:200]}"
                validation["results"].append(r)
                validation["checked"] += 1
                mark = "ok  " if r["materialized"] and not r["error"] else "FAIL"
                print(f"  {mark} {e.id[:62]:62s} goal_match={r['goal_matches']} "
                      f"leaks={r['later_leaks']} {r['error'][:70]}", flush=True)

    # ---- which of the constants a proof uses belong to the library itself ----
    declared = {e.name for e in all_entries}
    prefixes = tuple(sorted({e.name.rsplit(".", 1)[0] for e in all_entries}))
    for e in all_entries:
        e.project_premises = [c for c in e.used_constants
                              if c in declared or c.startswith(prefixes)]

    write_entries()

    tiers = Counter(e.tier for e in all_entries)
    tags = Counter(t for e in all_entries for t in e.structure_tags)
    flags = Counter(f for e in all_entries for f in e.flags)
    manifest = {
        "version": args.suffix, "subdir": args.subdir,
        "pin": pin, "mathlib_rev": rev,
        "built_at": time.strftime("%Y-%m-%dT%H:%M:%S"),
        "seconds": round(time.time() - t_start, 1),
        "resumed": args.resume,
        "n_modules": len(modules), "n_entries": len(all_entries),
        "n_steps": len(all_steps), "n_errors": len(errors),
        "validation": validation,
        "tiers": dict(tiers), "structure_tags": dict(tags), "flags": dict(flags),
        "per_module": per_module, "errors": errors,
    }
    man_f.write_text(json.dumps(manifest, indent=2, ensure_ascii=False))

    print(f"\n=== CORPUS {args.suffix} ===")
    print(f"  entries      {len(all_entries)}   -> {ent_f}")
    print(f"  step pairs   {len(all_steps)}   -> {step_f}")
    print(f"  errors       {len(errors)}   (recorded in manifest, not dropped)")
    print(f"  tiers        {dict(tiers)}")
    print(f"  flags        {dict(flags)}")
    print(f"  elapsed      {time.time() - t_start:.0f}s")
    if errors:
        print("\n  first errors:")
        for e in errors[:10]:
            print(f"    - {e}")


if __name__ == "__main__":
    main()
