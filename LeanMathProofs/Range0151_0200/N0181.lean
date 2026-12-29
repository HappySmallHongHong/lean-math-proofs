import Lean
/- Source: https://kzmurota.fpark.tmu.ac.jp/paper/121016rimsJUMP.pdf#page=9
One-dimensional specialization of Bouchet-Cunningham jump system 2-step axiom.
Prove no double gap between feasible integers; even integers give a model.
-/
namespace LeanMathProofs.Range0151_0200.N0181
def step (x y s : Int) := (s=1 ∧ x<y) ∨ (s = -1 ∧ y<x)
structure JS where
  S : Int → Prop
  nonempty : ∃ x, S x
  twoStep : ∀ x y s, S x → S y → step x y s → ¬ S (x+s) →
    ∃ t, step (x+s) y t ∧ S (x+s+t)
theorem noDoubleGap (J : JS) (x y : Int) (hx : J.S x) (hy : J.S y) (hxy : x<y) :
    J.S (x+1) ∨ J.S (x+2) := by
  by_cases h : J.S (x+1)
  · exact Or.inl h
  · obtain ⟨t,ht,hs⟩ := J.twoStep x y 1 hx hy (Or.inl ⟨rfl,hxy⟩) h
    rcases ht with ht|ht
    · have e : x+1+t=x+2 := by omega
      exact Or.inr (e ▸ hs)
    · exfalso; omega
def witness : JS where
  S x := x % 2 = 0
  nonempty := ⟨0,rfl⟩
  twoStep := by
    intro x y s hx hy hs hn
    rcases hs with hs|hs
    · refine ⟨1,Or.inl ⟨rfl,?_⟩,?_⟩ <;> omega
    · refine ⟨-1,Or.inr ⟨rfl,?_⟩,?_⟩ <;> omega
#print axioms noDoubleGap
#print axioms witness
end LeanMathProofs.Range0151_0200.N0181
