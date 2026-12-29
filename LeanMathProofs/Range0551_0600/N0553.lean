import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/- Axioms 15(6), 389 (2026), DOI 10.3390/axioms15060389,
   Theorems 3 and 4; parametrization of the unique source root via equation (10). -/
namespace LeanMathProofs.Range0551_0600.N0553
open Real
theorem solution {x y : ℝ} (hy : 0<y) (hy1 : y<1) (hx : x=y-y^3/3) :
    1+y^2>1+y^2-2*x^2/3 ∧
    1+y^2-2*x^2/3>y/x ∧ y/x>(1+y^2+2)/3 ∧
    (1+y^2+2)/3>(1+y^2)^(1/3:ℝ) ∧
    (x<1/3 → (3*(1+y^2)+6+2*x^4)/9>y/x) := by
  have hy2 : y^2<1 := by nlinarith
  have hxpos : 0<x := by rw [hx,show y-y^3/3=y*(1-y^2/3) by ring]; exact mul_pos hy (by linarith)
  have h3 : 0<y^5*(2*y^4-18*y^2+27)/81 := by
    have : 0<2*y^4-18*y^2+27 := by nlinarith [show 0≤y^4 by positivity]
    positivity
  have h4 : (1+y^2-2*x^2/3)*x-y=y^5*(2*y^4-18*y^2+27)/81 := by rw [hx]; ring
  have h5 : y-(1+y^2+2)/3*x=y^5/9 := by rw [hx]; ring
  have hcube : (1+y^2)<((1+y^2+2)/3)^3 := by
    have h : 0<y^4*(9+y^2)/27 := by positivity
    nlinarith
  have hR : ((1+y^2)^(1/3:ℝ))^3=1+y^2 := by
    rw [← rpow_natCast,← rpow_mul (by positivity),show (1/3:ℝ)*((3:ℕ):ℝ)=1 by norm_num,rpow_one]
  have hG : (1+y^2)^(1/3:ℝ)<(1+y^2+2)/3 := by
    apply (pow_lt_pow_iff_left₀ (rpow_nonneg (by positivity) _) (by positivity) (by norm_num : 3≠0)).mp
    rwa [hR]
  refine ⟨by nlinarith [sq_pos_of_pos hxpos],(div_lt_iff₀ hxpos).mpr (by linarith),
      (lt_div_iff₀ hxpos).mpr (by linarith [show 0<y^5/9 by positivity]),hG,?_⟩
  intro hsmall
  have hy' : y<7/20 := by
    by_contra H
    have hyy : 7/20≤y := le_of_not_gt H
    have H1 : 0≤(y-7/20)*(3-(y^2+y*(7/20)+(7/20)^2)) := by
      apply mul_nonneg (sub_nonneg.mpr hyy)
      nlinarith [sq_nonneg (y-7/20)]
    nlinarith
  have hy2' : y^2<(7/20)^2 := by nlinarith
  have hy10 : y^10<1 := pow_lt_one₀ hy.le hy1 (by norm_num)
  -- A simple stronger bound: y²<1/8 gives y⁶<1/512; y¹⁰<1.
  have hq : y^2<1/8 := by linarith
  have h6 : y^6<1/512 := by
    have H := pow_lt_pow_left₀ hq (sq_nonneg y) (by norm_num : (3:ℕ)≠0)
    convert H using 1 <;> ring
  have hpoly : 0< -2*y^10+30*y^8-180*y^6+540*y^4-810*y^2+243 := by
    nlinarith [show 0≤y^8 by positivity,show 0≤y^4 by positivity]
  have H : 0<y^5*(-2*y^10+30*y^8-180*y^6+540*y^4-810*y^2+243)/2187 := by positivity
  have hEq : (3*(1+y^2)+6+2*x^4)/9*x-y=y^5*(-2*y^10+30*y^8-180*y^6+540*y^4-810*y^2+243)/2187 := by rw [hx]; ring
  apply (div_lt_iff₀ hxpos).mpr
  linarith
#print axioms solution
end LeanMathProofs.Range0551_0600.N0553
