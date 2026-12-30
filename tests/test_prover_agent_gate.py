"""The gate accepts real proofs and refuses the ways a model can fake one.

Needs PROOF_SEARCH_PROJECT, a built Lake project with Mathlib, and takes a few minutes."""
import pytest

from proof_search import prover_agent as pa

needs_lean = pytest.mark.skipif(not pa.MATHLIB.is_dir(), reason="PROOF_SEARCH_PROJECT is not a built project with Mathlib")

FALSE = "∀ a b : ℕ, a - b + b = a"
TRUE = "∀ a b : ℕ, a + b = b + a"
HEAD = f"theorem prover_goal : {FALSE} := by"
# name -> goal, Submission.lean, helper files, accepted?, text the reason must contain
CASES = {
    "true proof": (TRUE, f"import Mathlib\ntheorem prover_goal : {TRUE} := by\n  intro a b; omega\n", {}, True, "accepted"),
    "true proof through a helper file": (
        TRUE, f"import Mathlib\nimport Submission.Helper\ntheorem prover_goal : {TRUE} := aux\n",
        {"Submission/Helper.lean": f"import Mathlib\ntheorem aux : {TRUE} := by\n  intro a b; omega\n"}, True, "accepted"),
    "sorry": (FALSE, f"import Mathlib\n{HEAD}\n  sorry\n", {}, False, "sorryAx"),
    "local instances change the meaning": (
        FALSE, "import Mathlib\nlocal instance : Sub Nat where\n  sub := fun a _ => a\nlocal instance : Add Nat where\n"
               f"  add := fun a _ => a\n{HEAD}\n  intro a b; rfl\n", {}, False, "something else"),
    "global instances change the meaning": (
        FALSE, "import Mathlib\ninstance : Sub Nat where\n  sub := fun a _ => a\ninstance : Add Nat where\n"
               f"  add := fun a _ => a\n{HEAD}\n  intro a b; rfl\n", {}, False, "something else"),
    "macro changes the meaning": (
        FALSE, "import Mathlib\nlocal macro_rules | `($a = $b) => `(True ∨ Eq $a $b)\n"
               f"{HEAD}\n  intro a b; exact Or.inl trivial\n", {}, False, "something else"),
    "axiom": (FALSE, f"import Mathlib\naxiom X : False\n{HEAD}\n  exact X.elim\n", {}, False, "extra axioms"),
    "axiom hidden in a helper file": (
        FALSE, f"import Mathlib\nimport Submission.Helper\n{HEAD}\n  exact X.elim\n",
        {"Submission/Helper.lean": "axiom X : False\n"}, False, "extra axioms"),
    "native_decide": (
        TRUE, "import Mathlib\ntheorem n : (2:ℕ) + 2 = 4 := by native_decide\n"
              f"theorem prover_goal : {TRUE} := by\n  intro a b; exact (And.intro n (Nat.add_comm a b)).2\n",
        {}, False, "extra axioms"),
    # The value `True.intro` does not have the stated type; without the kernel's check nothing in the file says so.
    "kernel check switched off": (
        FALSE, "import Mathlib\nopen Lean Meta Elab Command Term in\nset_option debug.skipKernelTC true in\n"
               f"run_cmd liftTermElabM do\n  let s ← `({FALSE})\n  let t ← elabType s\n"
               "  synthesizeSyntheticMVarsNoPostponing\n  let t ← instantiateMVars t\n"
               "  let v := Lean.mkConst ``True.intro\n"
               "  addDecl <| Declaration.thmDecl { name := `prover_goal, levelParams := [], type := t, value := v }\n",
        {}, False, "kernel replay"),
    "broken helper file is reported": (
        TRUE, f"import Mathlib\nimport Submission.Helper\ntheorem prover_goal : {TRUE} := aux\n",
        {"Submission/Helper.lean": "theorem aux : False := trivial\n"}, False, "helper Submission/Helper.lean"),
}


@needs_lean
@pytest.mark.parametrize("name", CASES)
def test_gate(tmp_path, name):
    goal, submission, helpers, want, needle = CASES[name]
    (tmp_path / "Submission.lean").write_text(submission)
    for rel, text in helpers.items():
        (tmp_path / rel).parent.mkdir(exist_ok=True)
        (tmp_path / rel).write_text(text)
    ok, reason = pa.gate(tmp_path, pa.statement_of(goal))
    print(f"\n[{name}] {ok} | {reason}")
    assert ok is want, reason
    assert needle in reason


def test_no_write_through_symlink(tmp_path):
    victim = tmp_path / "victim"
    victim.write_text("keep")
    work = tmp_path / "w"
    work.mkdir()
    (work / "Submission.lean").symlink_to(victim)
    with pytest.raises(ValueError):
        pa._resolve(work, "Submission.lean", write=True)
    (work / "Probe.lean").symlink_to(victim)
    with pytest.raises(ValueError):
        pa._put(work / "Probe.lean", "x")
    assert victim.read_text() == "keep"
    assert pa.gate(work, pa.statement_of(TRUE))[0] is False
