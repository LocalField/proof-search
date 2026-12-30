"""Screening of proposed steps before they reach Lean, the same for every arm.

* **Deny-list.** Lean runs code while it checks a file (`run_tac`, `#eval`, ...). The axiom check catches unsound proofs, not
  side effects, so such steps never reach the server. A denied step is recorded and counts as a failed attempt.
* **Rename table.** Models know older versions of Mathlib. `rename_table.tsv` holds pure renames only: same statement, same
  argument order.
"""
from __future__ import annotations

import re
from pathlib import Path

TABLE = Path(__file__).with_name("rename_table.tsv")

# Word-ish tokens that must not appear anywhere in a proposal.
DENY = [
    ("run_tac", r"\brun_tac\b"),
    ("run_cmd", r"\brun_cmd\b"),
    ("run_elab", r"\brun_elab\b"),
    ("#eval", r"#eval\b"),
    ("IO", r"(?<![\w.])IO\."),
    ("import", r"(?m)^\s*import\b"),
    ("axiom", r"\baxiom\b"),
    ("sorry", r"\bsorry\b"),
    ("admit", r"\badmit\b"),
    ("native_decide", r"\bnative_decide\b"),
    ("implemented_by", r"\bimplemented_by\b"),
    ("extern", r"@\[\s*extern\b"),
    ("unsafe", r"\bunsafe\b"),
    ("set_option", r"\bset_option\b"),
]
_DENY = [(name, re.compile(p)) for name, p in DENY]


def load_renames(path: Path = TABLE) -> list[tuple[re.Pattern, str, str]]:
    rows = []
    for line in path.read_text().splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        pat, repl, source = line.split("\t")[:3]
        rows.append((re.compile(pat), repl, source))
    return rows


_RENAMES = load_renames()


BARE_HAVE = "bare-have → `refine no_implicit_lambda% (have … := ?_; ?_)` (core syntax, Mathlib goal order)"


def normalize_bare_have(tactic: str) -> str | None:
    """A bare `have h : t` (no proof; it opens the goal `t` first, then the main goal) is Mathlib syntax, and parses only where
    `Mathlib.Tactic.Have` is imported. A benchmark entry has only its own file's imports. The core term below gives the same
    goals in the same order and parses everywhere; `tests/HaveOrder.lean` checks that. Returns None if this is not a bare
    `have`.
    """
    t = tactic.strip()
    if not re.match(r"have(\s|:)", t) or ":=" in t or " from " in t:
        return None
    lines = t.split("\n")
    if any(l and not l[0].isspace() for l in lines[1:]):      # a second tactic follows
        return None
    if any(l.lstrip().startswith("|") for l in lines[1:]):
        return None
    return f"refine no_implicit_lambda% ({t} := ?_; ?_)"


def screen(tactic: str) -> tuple[str, str | None, list[str]]:
    """Return `(tactic_after_renames, denied_reason_or_None, renames_applied)`."""
    for name, rx in _DENY:
        if rx.search(tactic):
            return tactic, name, []
    applied = []
    out = tactic
    for rx, repl, source in _RENAMES:
        new = rx.sub(repl, out)
        if new != out:
            applied.append(source)
            out = new
    bh = normalize_bare_have(out)
    if bh is not None:
        applied.append(BARE_HAVE)
        out = bh
    return out, None, applied


if __name__ == "__main__":  # self-test: python -m proof_search.kernel_loop.guard
    cases = [
        ("exact le_or_lt a b", "exact le_or_gt a b", None),
        ("exact Fin.le_or_lt a b", "exact Fin.le_or_lt a b", None),
        ("exact tsum_le_tsum h hf hg", "exact Summable.tsum_le_tsum h hf hg", None),
        ("exact ENNReal.tsum_le_tsum h", "exact ENNReal.tsum_le_tsum h", None),
        ("simp [Finset.sum_comm] at h\n  rw [show (∑ i in s, f i) = 0 from h]",
         "simp [Finset.sum_comm] at h\n  rw [show (∑ i ∈ s, f i) = 0 from h]", None),
        ("∏ x in Finset.range n, f x", "∏ x ∈ Finset.range n, f x", None),
        ("run_tac do IO.println 1", None, "run_tac"),
        ("native_decide", None, "native_decide"),
        ("simp [sorry_lemma]", "simp [sorry_lemma]", None),
        ("exact h.trans (le_of_lt hx)", "exact h.trans (le_of_lt hx)", None),
        ("have l3 : (n : ℂ) * 2 = 2 * (n : ℂ)", "refine no_implicit_lambda% (have l3 : (n : ℂ) * 2 = 2 * (n : ℂ) := ?_; ?_)", None),
        ("have : ¬ IsUnit p", "refine no_implicit_lambda% (have : ¬ IsUnit p := ?_; ?_)", None),
        ("have h2 : ¬(f =\n  X ^ 4 + 1)", "refine no_implicit_lambda% (have h2 : ¬(f =\n  X ^ 4 + 1) := ?_; ?_)", None),
        ("have h : p := hp", "have h : p := hp", None),
        ("have h : p\nexact foo", "have h : p\nexact foo", None),
        ("have h : p := by\n  simp", "have h : p := by\n  simp", None),
        ("haveI := foo", "haveI := foo", None),
    ]
    bad = 0
    for src, want, want_deny in cases:
        got, deny, _ = screen(src)
        ok = (deny == want_deny) and (want is None or got == want)
        bad += not ok
        print(("ok  " if ok else "FAIL"), repr(src[:50]), "->", repr(got[:60]), deny)
    raise SystemExit(1 if bad else 0)
