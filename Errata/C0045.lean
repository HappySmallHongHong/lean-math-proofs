import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic

/-! Radulescu et al. (2012), Theorem 3.5, p. 207.
https://files.ele-math.com/articles/mia-15-16.pdf#page=9
The logarithm quotient is real-valued, rather than natural-valued.
This companion verifies a strict bracket and rules out every natural value.
-/
namespace LeanMathProofs.Corrections.C0045

noncomputable def psi (r : ℕ) : ℝ :=
  Real.log ((4:ℝ)^r + 9^r) / Real.log (8/5)

theorem bracket : (5 : ℝ) < psi 1 ∧ psi 1 < 6 := by
  have hlog : 0 < Real.log (8/5:ℝ) := Real.log_pos (by norm_num)
  have h5 : (8/5:ℝ)^5 < 13 := by norm_num
  have h6 : (13:ℝ) < (8/5:ℝ)^6 := by norm_num
  have he5 := Real.log_lt_log (by positivity : 0 < (8/5:ℝ)^5) h5
  have he6 := Real.log_lt_log (by norm_num : (0:ℝ) < 13) h6
  rw [Real.log_pow] at he5 he6
  unfold psi
  norm_num only [pow_one, show (4:ℝ)+9=13 by norm_num]
  constructor
  · exact (lt_div_iff₀ hlog).2 he5
  · exact (div_lt_iff₀ hlog).2 he6

theorem not_nat : ¬ ∃ n : ℕ, (n : ℝ) = psi 1 := by
  rintro ⟨n, hn⟩
  obtain ⟨hl, hu⟩ := bracket
  rw [← hn] at hl hu
  have h₁ : 5 < n := by exact_mod_cast hl
  have h₂ : n < 6 := by exact_mod_cast hu
  omega

theorem real_defined (r : ℕ) : 0 < psi r := by
  have hpow : (1:ℝ) ≤ 4^r := one_le_pow₀ (by norm_num)
  have hpos : (0:ℝ) < 9^r := by positivity
  have hsum : (1:ℝ) < 4^r + 9^r := by linarith
  exact div_pos (Real.log_pos hsum) (Real.log_pos (by norm_num))

#print axioms bracket
#print axioms not_nat
#print axioms real_defined
end LeanMathProofs.Corrections.C0045
