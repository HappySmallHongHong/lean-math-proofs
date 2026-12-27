import Mathlib.Tactic
namespace Batch24.CloseFactorizationDeterminants
-- INTEGERS 26 (2026) A141, Lemmas 2–3 (determinant identity and order).
def D (a b : Fin 3 → ℝ) (i j : Fin 3) := a i*b j-a j*b i
theorem solution (a b : Fin 3 → ℝ) (h0 : 0<a 0) (h1 : a 0<a 1)
    (h2 : a 1<a 2) (h21 : 0<D a b 1 0) (h32 : 0<D a b 2 1) :
    D a b 2 0*a 1-D a b 1 0*a 2=D a b 2 1*a 0 ∧
    D a b 2 0*b 1-D a b 1 0*b 2=D a b 2 1*b 0 ∧
    D a b 2 0>D a b 1 0 := by
  have ha : D a b 2 0*a 1-D a b 1 0*a 2=D a b 2 1*a 0 := by unfold D;ring
  have hb : D a b 2 0*b 1-D a b 1 0*b 2=D a b 2 1*b 0 := by unfold D;ring
  refine ⟨ha,hb,?_⟩
  by_contra H
  push_neg at H
  have h1' : 0<a 1 := lt_trans h0 h1
  nlinarith [mul_pos h32 h0,mul_nonneg (sub_nonneg.mpr H) h1'.le,
    mul_pos h21 (sub_pos.mpr h2)]
#print axioms solution
end Batch24.CloseFactorizationDeterminants
