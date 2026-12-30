import Mathlib

/- LjungBoxTwoLag — NIST Engineering Statistics Handbook §6.4.4.8.1 Box–Ljung, definition and formula; Ljung Box 1978 Biometrika 65:297–303
Two lag weights n(n+2)/(n-k) with n>2, bounds relative to Box–Pierce statistic; abstract endpoint equality, actual centered alternating4 nonzero lag witness. No asymptotics or claim endpoint autocorrelations realizable.
https://www.itl.nist.gov/div898/handbook/pmc/section4/pmc4481.htm -/

namespace LeanMathProofs.Range1701_1750.N1748
noncomputable section
-- Source two-lag form: n(n+2) sum rho_k²/(n-k), compare original Box-Pierce.
def statistic (n r s : ℝ) := n*(n+2)*(r^2/(n-1)+s^2/(n-2))
def pierce (n r s : ℝ) := n*(r^2+s^2)
theorem weight_bounds (n r s : ℝ) (hn : 2 < n) :
  (n+2)/(n-1)*pierce n r s ≤ statistic n r s ∧
    statistic n r s ≤ (n+2)/(n-2)*pierce n r s := by
  have h1 : 0 < n-1 := by linarith
  have h2 : 0 < n-2 := by linarith
  have hp : 0 < n*(n+2) := by positivity
  have hr : 0 ≤ r^2 := sq_nonneg _
  have hs : 0 ≤ s^2 := sq_nonneg _
  constructor <;> unfold pierce statistic
  · apply (sub_nonneg.mp ?_)
    calc
      n*(n+2)*(r^2/(n-1)+s^2/(n-2))-(n+2)/(n-1)*(n*(r^2+s^2)) =
          n*(n+2)*s^2/((n-1)*(n-2)) := by field_simp; ring
      _ ≥ 0 := by positivity
  · apply (sub_nonneg.mp ?_)
    calc
      (n+2)/(n-2)*(n*(r^2+s^2))-n*(n+2)*(r^2/(n-1)+s^2/(n-2)) =
        n*(n+2)*r^2/((n-1)*(n-2)) := by field_simp; ring
      _ ≥ 0 := by positivity
theorem sharp_both (n : ℝ) :
 statistic n 1 0=(n+2)/(n-1)*pierce n 1 0 ∧
 statistic n 0 1=(n+2)/(n-2)*pierce n 0 1 := by
  constructor <;> unfold statistic pierce <;> ring
-- Alternating centered sample of length 4, autocorrelations -3/4 and 1/2.
theorem witness : statistic 4 (-3/4) (1/2)=15/2 ∧ pierce 4 (-3/4) (1/2)=13/4 := by norm_num [statistic,pierce]
def lag1Four (a b c d : ℝ) := (a*b+b*c+c*d)/(a^2+b^2+c^2+d^2)
def lag2Four (a b c d : ℝ) := (a*c+b*d)/(a^2+b^2+c^2+d^2)
theorem true_sample_witness : (1:ℝ)+(-1)+1+(-1)=0 ∧
 lag1Four 1 (-1) 1 (-1)=(-3/4) ∧ lag2Four 1 (-1) 1 (-1)=1/2 ∧
 statistic 4 (lag1Four 1 (-1) 1 (-1)) (lag2Four 1 (-1) 1 (-1))=15/2 := by
 norm_num [lag1Four,lag2Four,statistic]
#print axioms true_sample_witness
#print axioms weight_bounds
#print axioms sharp_both
#print axioms witness
end
end LeanMathProofs.Range1701_1750.N1748
