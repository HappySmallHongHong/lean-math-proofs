import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Bakherad, Kittaneh, Krnić, JMI 19 (2025), 683–701, Theorem 3,
p.691, https://doi.org/10.7153/jmi-2025-19-43. Arbitrary means applied
to the two square-root intermediates. Includes zero endpoints. -/
namespace LeanMathProofs.Range0301_0350.N0336

def IsMean (m : ℝ → ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → min a b ≤ m a b ∧ m a b ≤ max a b

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) (s t r : ℝ → ℝ → ℝ) (hs:IsMean s) (ht:IsMean t) (hr:IsMean r) :
    let a := ‖inner (𝕜:=ℂ) x y‖
    let b := ‖x‖*‖y‖
    a ≤ r (Real.sqrt (a*s a b)) (Real.sqrt (b*t a b)) ∧
    r (Real.sqrt (a*s a b)) (Real.sqrt (b*t a b)) ≤ b := by
  dsimp
  set a := ‖inner (𝕜:=ℂ) x y‖
  set b := ‖x‖*‖y‖
  have hab : a ≤ b := norm_inner_le_norm x y
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := ha.trans hab
  have S := hs a b ha hb
  have T := ht a b ha hb
  rw [min_eq_left hab,max_eq_right hab] at S T
  have p1 : a*a ≤ a*s a b := mul_le_mul_of_nonneg_left S.1 ha
  have p2 : a*s a b ≤ b*b := mul_le_mul hab S.2 (ha.trans S.1) hb
  have q1 : a*a ≤ b*t a b := mul_le_mul hab T.1 ha hb
  have q2 : b*t a b ≤ b*b := mul_le_mul_of_nonneg_left T.2 hb
  have A1 := Real.sqrt_le_sqrt p1
  have A2 := Real.sqrt_le_sqrt p2
  have B1 := Real.sqrt_le_sqrt q1
  have B2 := Real.sqrt_le_sqrt q2
  rw [Real.sqrt_mul_self ha] at A1 B1
  rw [Real.sqrt_mul_self hb] at A2 B2
  have R := hr (Real.sqrt (a*s a b)) (Real.sqrt (b*t a b)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact ⟨(le_min A1 B1).trans R.1,R.2.trans (max_le A2 B2)⟩
#print axioms solution
end LeanMathProofs.Range0301_0350.N0336
