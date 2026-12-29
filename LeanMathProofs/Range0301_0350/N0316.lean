import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-! Radulescu et al. (2012), Theorem 3.5. The logarithm ratio is real-valued.
https://files.ele-math.com/articles/mia-15-16.pdf#page=9 -/
namespace LeanMathProofs.Range0301_0350.N0316
noncomputable def psi (r : ℕ) : ℝ := Real.log ((4:ℝ)^r+9^r)/Real.log (8/5)
theorem necessary (m n : ℕ) (hm : Odd m) (hn : Odd n)
    (h : ∀ x y z : ℝ, 0≤x^m*(x+y)^n+y^m*(y+z)^n+z^m*(z+x)^n) :
    (n:ℝ)≤psi m := by
  have he := h (-1) 9 (-4)
  norm_num [hm.neg_one_pow,hm.neg_pow,hn.neg_pow] at he
  have hp : 0<(5:ℝ)^n := by positivity
  have hineq : (8/5:ℝ)^n≤(4:ℝ)^m+9^m := by
    rw [div_pow,div_le_iff₀ hp]
    nlinarith
  have hl := Real.log_le_log (by positivity : 0<(8/5:ℝ)^n) hineq
  rw [Real.log_pow] at hl
  have hlog : 0<Real.log (8/5:ℝ) := Real.log_pos (by norm_num)
  unfold psi
  exact (le_div_iff₀ hlog).2 hl
theorem linear_bound (r : ℕ) (hr : 3≤r) : psi r ≤ (237/50:ℝ)*r := by
  let k : ℝ := (r:ℝ)/3
  have hr' : (3:ℝ)≤r := by exact_mod_cast hr
  have hk : 1≤k := by dsimp [k]; linarith
  have h793 : 0<(793:ℝ) := by norm_num
  have ha : 0≤(64:ℝ)/793 := by norm_num
  have hb : 0≤(729:ℝ)/793 := by norm_num
  have ha' : (64:ℝ)/793≤1 := by norm_num
  have hb' : (729:ℝ)/793≤1 := by norm_num
  have h1 := Real.rpow_le_self_of_le_one ha ha' hk
  have h2 := Real.rpow_le_self_of_le_one hb hb' hk
  have hsum : (64/793:ℝ)^k+(729/793:ℝ)^k≤1 := by linarith
  rw [Real.div_rpow (by norm_num : 0≤(64:ℝ)) h793.le,Real.div_rpow (by norm_num : 0≤(729:ℝ)) h793.le,← add_div] at hsum
  have hp := (div_le_iff₀ (Real.rpow_pos_of_pos h793 k)).1 hsum
  rw [one_mul] at hp
  have he1 : (64:ℝ)^k=(4:ℝ)^r := by
    rw [show (64:ℝ)=(4:ℝ)^(3:ℝ) by norm_num,← Real.rpow_mul (by norm_num : 0≤(4:ℝ))]
    have he : 3*k=(r:ℝ) := by dsimp [k]; ring
    rw [he,Real.rpow_natCast]
  have he2 : (729:ℝ)^k=(9:ℝ)^r := by
    rw [show (729:ℝ)=(9:ℝ)^(3:ℝ) by norm_num,← Real.rpow_mul (by norm_num : 0≤(9:ℝ))]
    have he : 3*k=(r:ℝ) := by dsimp [k]; ring
    rw [he,Real.rpow_natCast]
  rw [he1,he2] at hp
  have hlog := Real.log_le_log (by positivity : 0<(4:ℝ)^r+9^r) hp
  rw [Real.log_rpow h793] at hlog
  have hrat : (793:ℝ)^50 ≤ (8/5:ℝ)^711 := by norm_num
  have hl := Real.log_le_log (by positivity : 0<(793:ℝ)^50) hrat
  rw [Real.log_pow,Real.log_pow] at hl
  have hL : 0<Real.log (8/5:ℝ) := Real.log_pos (by norm_num)
  have hM := mul_nonneg (show 0≤(r:ℝ) by positivity) (show 0≤711*Real.log (8/5:ℝ)-50*Real.log 793 by linarith)
  unfold psi
  apply (div_le_iff₀ hL).2
  dsimp [k] at hlog
  nlinarith only [hlog,hM]
#print axioms necessary
#print axioms linear_bound
end LeanMathProofs.Range0301_0350.N0316
