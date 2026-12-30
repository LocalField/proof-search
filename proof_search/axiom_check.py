"""Does a proof depend on `sorry`? Lean's own `#print axioms` decides.

Searching for the word `sorry` is not enough:

    theorem a (n : Nat) : n + 0 = n := by sorry
    theorem b (n : Nat) : n + 0 = n := a n

`b` does not contain the word and gives no warning, yet it depends on `sorryAx` as much as `a` does. `#print axioms` says so.
A text search may reject a proof early; only this check may accept one.
"""

from __future__ import annotations

import re
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path

from proof_search.config import PROJECT

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SORRY_AX = "sorryAx"

# A name may contain `'`: for `foo'` Lean prints `'foo''`. So match up to the fixed words that follow.
AX_LINE = re.compile(r"'(.+?)' depends on axioms: \[([^\]]*)\]")
NO_AX = re.compile(r"'(.+?)' does not depend on any axioms")


@dataclass
class Closure:
    """A proof to certify: `theorem <ident> : <statement> := <proof_term>`."""
    ident: str
    statement: str
    proof_term: str


@dataclass
class AxiomVerdict:
    ident: str
    axioms: list[str]
    sound: bool
    reason: str = ""


def verify_closures(
    closures: list[Closure],
    imports: list[str],
    timeout: int = 900,
) -> dict[str, AxiomVerdict]:
    """Check many proofs in one Lean run. A proof with no verdict in the output counts as unsound: something that failed to
    compile prints no `#print axioms` line."""
    body = ["import " + i for i in imports]
    body.append("")
    for c in closures:
        body.append(f"theorem {c.ident} : {c.statement} := {c.proof_term}")
        body.append(f"#print axioms {c.ident}")
    src = "\n".join(body) + "\n"

    with tempfile.TemporaryDirectory() as td:
        f = Path(td) / "AxCheck.lean"
        f.write_text(src)
        proc = subprocess.run(
            ["lake", "env", "lean", str(f)],
            cwd=PROJECT, capture_output=True, text=True, timeout=timeout,
        )
    out = proc.stdout + "\n" + proc.stderr

    seen: dict[str, list[str]] = {}
    for m in AX_LINE.finditer(out):
        name = m.group(1).split(".")[-1]
        seen[name] = [a.strip() for a in m.group(2).split(",") if a.strip()]
    for m in NO_AX.finditer(out):
        seen[m.group(1).split(".")[-1]] = []

    verdicts: dict[str, AxiomVerdict] = {}
    for c in closures:
        if c.ident not in seen:
            verdicts[c.ident] = AxiomVerdict(
                c.ident, [], False,
                "no `#print axioms` output — the proof did not compile; "
                "absence of a verdict is not a pass",
            )
            continue
        ax = seen[c.ident]
        if SORRY_AX in ax:
            verdicts[c.ident] = AxiomVerdict(c.ident, ax, False, "depends on sorryAx")
        elif set(ax) - ALLOWED_AXIOMS:
            verdicts[c.ident] = AxiomVerdict(
                c.ident, ax, False,
                f"axioms outside the accepted set: {sorted(set(ax) - ALLOWED_AXIOMS)}",
            )
        else:
            verdicts[c.ident] = AxiomVerdict(c.ident, ax, True, "")
    return verdicts
