import Lean
/- Source: https://emis.de/ft/12111 (Chajda, Relatively pseudocomplemented directoids, D1–D3).
Derive the directed partial order induced by the groupoid laws. -/
namespace LeanMathProofs.Range0151_0200.N0163
structure D (α : Type) where
  op : α → α → α
  idem : ∀ x, op x x = x
  comm : ∀ x y, op x y = op y x
  weakAssoc : ∀ x y z, op x (op (op x y) z) = op (op x y) z
def le {α} (A : D α) (x y : α) := A.op x y = x
theorem lower {α} (A : D α) (x y : α) : le A (A.op x y) x := by
  unfold le
  rw [A.comm (A.op x y) x]
  simpa only [A.idem] using A.weakAssoc x x y
theorem trans {α} (A : D α) (x y z : α) (h₁ : le A x y) (h₂ : le A y z) : le A x z := by
  unfold le at *
  have h := A.weakAssoc z y x
  rw [A.comm z y,h₂,A.comm y x,h₁,A.comm z x] at h
  exact h
theorem antisymm {α} (A : D α) (x y : α) (h₁ : le A x y) (h₂ : le A y x) : x=y := by
  exact h₁.symm.trans ((A.comm x y).trans h₂)
def witness : D Bool where
  op := Bool.and
  idem := by decide
  comm := by decide
  weakAssoc := by decide
#print axioms lower
#print axioms trans
#print axioms antisymm
#print axioms witness
end LeanMathProofs.Range0151_0200.N0163
