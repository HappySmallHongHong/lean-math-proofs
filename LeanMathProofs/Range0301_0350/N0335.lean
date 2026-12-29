import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Basic

/- Bakherad, Kittaneh, Krnić, JMI 19 (2025), 683–701,
Theorem 1, Eq.(15), p.687, https://doi.org/10.7153/jmi-2025-19-43.
Arbitrary scalar means on nonnegative reals. Completeness is not needed. -/
namespace LeanMathProofs.Range0301_0350.N0335
open scoped ComplexOrder
def IsMean (m : ℝ → ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → min a b ≤ m a b ∧ m a b ≤ max a b

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) (s t r : ℝ → ℝ → ℝ) (hs:IsMean s) (ht:IsMean t) (hr:IsMean r) :
    let a := ‖inner (𝕜:=ℂ) x y‖
    let b := ‖x‖*‖y‖
    a ≤ r (s a b) (t a b) ∧ r (s a b) (t a b) ≤ b := by
  dsimp
  set a := ‖inner (𝕜:=ℂ) x y‖
  set b := ‖x‖*‖y‖
  have hab : a ≤ b := norm_inner_le_norm x y
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := ha.trans hab
  have S := hs a b ha hb
  have T := ht a b ha hb
  rw [min_eq_left hab,max_eq_right hab] at S T
  have R := hr (s a b) (t a b) (ha.trans S.1) (ha.trans T.1)
  exact ⟨(le_min S.1 T.1).trans R.1,R.2.trans (max_le S.2 T.2)⟩
#print axioms solution
end LeanMathProofs.Range0301_0350.N0335
