"""The search, the screening of steps, and the text tools. No Lean needed: Lean's side is played by a small stand-in."""
from types import SimpleNamespace

import pytest

from proof_search import heldout_corpus as hc
from proof_search.axiom_check import AX_LINE, NO_AX
from proof_search.bfs_search import best_first_search
from proof_search.bfs_tactic_generator import TacticCandidate
from proof_search.kernel_loop.guard import screen
from proof_search.lean_scan import decl_head, open_scopes, split_decl


# --- the search ---

class Counter:
    """States are numbers, `dec` counts down, and 0 is proved."""

    def goal_start(self, goal):
        return self.state(int(goal))

    @staticmethod
    def state(n):
        class S(SimpleNamespace):
            def __str__(self):
                return str(self.n)
        return S(n=n, is_solved=n == 0)

    def goal_tactic(self, state, tactic):
        if tactic == "dec":
            return self.state(state.n - 1)
        if tactic == "stay":
            return self.state(state.n)
        raise RuntimeError("unknown tactic")


def fixed(*tactics):
    return lambda _state, _n: [TacticCandidate(tactic=t) for t in tactics]


def test_search_keeps_intermediate_states():
    r = best_first_search(Counter(), "3", fixed("bad", "stay", "dec"))
    assert r.solved and r.proof_path == ["dec", "dec", "dec"]
    assert [e["ok"] for e in r.trace[:3]] == [False, True, True]


def test_search_stops():
    assert best_first_search(Counter(), "1", fixed("stay")).exhausted              # a step that changes nothing cannot loop
    r = best_first_search(Counter(), "50", fixed("dec"), max_nodes=5, max_depth=100)
    assert not r.solved and r.nodes_expanded == 5
    assert best_first_search(Counter(), "9", fixed("dec"), max_depth=4).max_depth_reached == 4


def test_a_failing_model_is_an_error():
    def broken(_state, _n):
        raise RuntimeError("server down")
    with pytest.raises(RuntimeError):
        best_first_search(Counter(), "1", broken)


# --- screening ---

@pytest.mark.parametrize("step,reason", [("run_tac do IO.println 1", "run_tac"), ("native_decide", "native_decide"),
                                         ("exact sorry", "sorry"), ("set_option debug.skipKernelTC true in simp", "set_option")])
def test_denied(step, reason):
    assert screen(step)[1] == reason


@pytest.mark.parametrize("step,want", [
    ("exact le_or_lt a b", "exact le_or_gt a b"),
    ("exact Fin.le_or_lt a b", "exact Fin.le_or_lt a b"),
    ("rw [show (∑ i in s, f i) = 0 from h]", "rw [show (∑ i ∈ s, f i) = 0 from h]"),
    ("have : ¬ IsUnit p", "refine no_implicit_lambda% (have : ¬ IsUnit p := ?_; ?_)"),
    ("have h : p := hp", "have h : p := hp"),
    ("simp [sorry_lemma]", "simp [sorry_lemma]"),
])
def test_renames(step, want):
    assert screen(step)[:2] == (want, None)


# --- reading Lean ---

def test_axiom_lines_with_primed_names():
    m = AX_LINE.search("'A.foo'' depends on axioms: [propext,\n Quot.sound]")
    assert m.group(1) == "A.foo'" and [a.strip() for a in m.group(2).split(",")] == ["propext", "Quot.sound"]
    assert NO_AX.search("'foo'' does not depend on any axioms").group(1) == "foo'"


@pytest.mark.parametrize("decl,statement,proof", [
    ("theorem X (n : ℕ) : f (n := n) = 0 := by simp", "theorem X (n : ℕ) : f (n := n) = 0", "by simp"),
    ("theorem X : P A where\n  a := h1\n  b := h2", "theorem X : P A", "where\n  a := h1\n  b := h2"),
    ("theorem X : ∀ n, P n\n  | 0 => by have h := a; exact h\n  | n + 1 => b n", "theorem X : ∀ n, P n",
     "| 0 => by have h := a; exact h\n  | n + 1 => b n"),
    ("theorem X :\n    let U := ker A\n    P U := by\n  exact foo", "theorem X :\n    let U := ker A\n    P U", "by\n  exact foo"),
    ("theorem X :\n    |x| ≤ M := foo", "theorem X :\n    |x| ≤ M", "foo"),
])
def test_split(decl, statement, proof):
    assert split_decl(decl) == (statement, proof)


def test_declaration_heads_and_scopes():
    assert decl_head("open Foo in\n/-- doc -/\n@[simp] protected theorem bar (x : ℕ) : x = x") == ("theorem", "bar")
    assert decl_head("omit [Fintype n] in\nlemma baz : True") == ("lemma", "baz")
    assert decl_head("open Foo") is None
    assert open_scopes("namespace A.B\nnoncomputable section\n/- end -/\nsection C\nend C\n") == ["A.B", None]


def test_conclusion_ignores_qualification_only():
    assert hc.conclusion("a : ZMod 2\n⊢ Foo.ε (a + 1) = Foo.ε a") == hc.conclusion("⊢ ε (a + 1) = ε a")
    assert hc.conclusion("⊢ Foo.ε (a + 1) = 0") != hc.conclusion("⊢ ε (a + 1) = ε a")


SOURCE = """import Mathlib

namespace Lib
noncomputable local instance inst1 : Inhabited ℕ := ⟨0⟩
section
local instance inst2 : Inhabited ℤ := ⟨0⟩
end
theorem a : 1 = 1 := rfl
theorem pow (n : ℕ) : P n
  | 0 => foo
theorem later : 2 = 2 := rfl
end Lib
"""


def test_the_check_sees_nothing_after_the_target(tmp_path, monkeypatch):
    monkeypatch.setattr(hc, "PROJECT", tmp_path)
    (tmp_path / "Lib.lean").write_text(SOURCE)
    body, imports, sha = hc.read_module(tmp_path / "Lib.lean")
    assert imports == ["Mathlib"] and len(body) == len(SOURCE.replace("import Mathlib", ""))
    entry = {"id": "Lib::Lib.pow", "name": "Lib.pow", "file": "Lib.lean", "statement": "theorem pow (n : ℕ) : P n",
             "byte_begin": len(body[:body.index("theorem pow")].encode()), "file_sha256": sha, "context": "namespace Lib"}
    src = hc.closure_source(entry, "| 0 => foo")
    assert "theorem a" in src and "later" not in src and ":= |" not in src
    assert src.rstrip().endswith("#print axioms Lib.pow") and "end Lib" in src
    prefix = body[:body.index("theorem pow")]
    assert hc.local_instances_in_scope(prefix) == ["inst1"]
    (tmp_path / "Lib.lean").write_text(SOURCE + "-- edited\n")
    with pytest.raises(hc.SourceDrift):
        hc.materialize(None, entry)
