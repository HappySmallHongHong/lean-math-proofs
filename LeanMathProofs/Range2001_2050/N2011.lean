import Mathlib
/- AllanOverlapQuadraticPhase — AllanTools oadev Notes normalized lag second differences squared, N-2m terms
Pure abstract polynomial scalar samples with lag m and positive term count q=N-2m. Exact second difference constant for quadratic input, overlapping statistic2*c²*m²/tau² and finite scales. No actual clock, sensing or physical performance claim.
https://allantools.readthedocs.io/en/latest/functions.html -/
namespace LeanMathProofs.Range2001_2050.N2011
open scoped BigOperators
def phase (a b c:ℚ) (i:ℕ) := a+b*i+c*(i:ℚ)^2
def d2 (a b c:ℚ) (i m:ℕ) := phase a b c (i+2*m)-2*phase a b c (i+m)+phase a b c i
theorem constant_second_difference (a b c:ℚ) (i m:ℕ) :
    d2 a b c i m=2*c*(m:ℚ)^2 := by
  unfold d2 phase
  push_cast
  ring
def variance (a b c tau:ℚ) (m q:ℕ) :=
    (∑ i:Fin q,(d2 a b c i.val m)^2)/(2*((m:ℚ)*tau)^2*q)
theorem overlapping_quadratic (a b c tau:ℚ) (m q:ℕ) (hm : 0 < m) (hq : 0 < q) (ht : tau ≠ 0) :
    variance a b c tau m q=2*c^2*(m:ℚ)^2/tau^2 := by
  have h1 : (m:ℚ) ≠ 0 := by positivity
  have h2 : (q:ℚ) ≠ 0 := by positivity
  unfold variance
  simp_rw [constant_second_difference]
  simp
  field_simp
  ring
theorem actual_scale :
    variance 0 0 1 1 1 6=2 ∧ variance 0 0 1 1 2 4=8 := by
  rw [overlapping_quadratic 0 0 1 1 1 6 (by decide) (by decide) (by norm_num),
      overlapping_quadratic 0 0 1 1 2 4 (by decide) (by decide) (by norm_num)]
  norm_num
#print axioms constant_second_difference
#print axioms overlapping_quadratic
#print axioms actual_scale
end LeanMathProofs.Range2001_2050.N2011
