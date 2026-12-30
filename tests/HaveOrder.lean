-- core only: the rewrite must give [T, main] (Mathlib's bare-`have` order), name kept, `this` default
example (p q : Prop) (hp : p) (hpq : p → q) : q := by
  refine no_implicit_lambda% (have h : p := ?_; ?_)
  · exact hp
  · exact hpq h
example (p q : Prop) (hp : p) (hpq : p → q) : q := by
  refine no_implicit_lambda% (have : p := ?_; ?_)
  · exact hp
  · exact hpq this
example (p q r : Prop) (hp : p) (hpq : p → q) (hr : r) : q ∧ r := by
  constructor
  refine no_implicit_lambda% (have h : p := ?_; ?_)
  · exact hp
  · exact hpq h
  · exact hr
example (q : Nat → Prop) (h0 : ∀ n, q n) : ∀ {n : Nat}, q n := by
  refine no_implicit_lambda% (have h : True := ?_; ?_)
  · trivial
  · intro n; exact h0 n
