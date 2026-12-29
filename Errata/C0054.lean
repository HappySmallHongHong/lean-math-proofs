import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! Independent local proof correction, not publisher erratum:
Li Tang, Donghai Ji, Xiaomei Wang, MIA 27 (2024), 347–359,
doi:10.7153/mia-2024-27-25. Theorem 1 p.350 allows 1≤p; proof p.351
claims the test-vector lower-bound function is strictly increasing on [0,2].
The endpoint p=1 is constant, hence only nondecreasing. This finding does
not invalidate the theorem's conclusion. https://files.ele-math.com/articles/mia-27-25.pdf#page=5
-/
namespace LeanMathProofs.Corrections.C0054
noncomputable def lowerBound (p a:ℝ) : ℝ :=
    (a+2)^p/((2:ℝ)^(p-2)*((2:ℝ)^p+a^p))

theorem endpoint_constant (a:ℝ) (ha:0≤a) : lowerBound 1 a=2 := by
  unfold lowerBound
  norm_num [Real.rpow_one,Real.rpow_neg_one]
  have h : a+2≠0 := by linarith
  field_simp
  ring

theorem corrected_endpoint_monotone : MonotoneOn (lowerBound 1) (Set.Icc 0 2) := by
  intro a ha b hb _
  rw [endpoint_constant a ha.1,endpoint_constant b hb.1]

theorem printed_strict_increase_false : ¬StrictMonoOn (lowerBound 1) (Set.Icc 0 2) := by
  intro h
  have h01 := h (show (0:ℝ)∈Set.Icc 0 2 by norm_num)
    (show (2:ℝ)∈Set.Icc 0 2 by norm_num) (show (0:ℝ)<2 by norm_num)
  rw [endpoint_constant 0 (by norm_num),endpoint_constant 2 (by norm_num)] at h01
  exact (lt_irrefl _) h01

theorem every_point_maximizes_at_endpoint (a b:ℝ) (ha: a∈Set.Icc 0 2)
    (hb:b∈Set.Icc 0 2) : lowerBound 1 b≤lowerBound 1 a := by
  rw [endpoint_constant a ha.1,endpoint_constant b hb.1]

#print axioms endpoint_constant
#print axioms corrected_endpoint_monotone
#print axioms printed_strict_increase_false
#print axioms every_point_maximizes_at_endpoint
end LeanMathProofs.Corrections.C0054
