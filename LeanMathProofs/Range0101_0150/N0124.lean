import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! Dorin Marghidanu, *Extensions and refinements for Nesbitt and Cîrtoaje inequalities*,
Romanian Mathematical Magazine, 2023-10-06, Proposition 1. https://www.ssmrmh.ro/wp-content/uploads/2023/10/EXTENSIONS-AND-REFINEMENTS-FOR-NESBITT-AND-C%C3%8ERTOAJES-INEQUALITIES.pdf#page=3
-/
namespace LeanMathProofs.Range0101_0150.N0124
private theorem term (a b c s t : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hs : 0≤s) (hst : s≤t) :
    0 ≤ (a^s*b^s*(a^(t-s)-b^(t-s)))*
      (1/((b^t+c^t)*(b^s+c^s))-1/((a^t+c^t)*(a^s+c^s))) := by
  have ht : 0≤t := hs.trans hst
  have hts : 0≤t-s := sub_nonneg.mpr hst
  have Da : 0<(a^t+c^t)*(a^s+c^s) := by positivity
  have Db : 0<(b^t+c^t)*(b^s+c^s) := by positivity
  by_cases hab : a≤b
  · have h1 := Real.rpow_le_rpow ha.le hab hts
    have h2 := Real.rpow_le_rpow ha.le hab ht
    have h3 := Real.rpow_le_rpow ha.le hab hs
    have hd : (a^t+c^t)*(a^s+c^s) ≤ (b^t+c^t)*(b^s+c^s) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have hh : 1/((b^t+c^t)*(b^s+c^s)) ≤ 1/((a^t+c^t)*(a^s+c^s)) :=
      one_div_le_one_div_of_le Da hd
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h1))
      (sub_nonpos.mpr hh)
  · have hba : b≤a := le_of_lt (lt_of_not_ge hab)
    have h1 := Real.rpow_le_rpow hb.le hba hts
    have h2 := Real.rpow_le_rpow hb.le hba ht
    have h3 := Real.rpow_le_rpow hb.le hba hs
    have hd : (b^t+c^t)*(b^s+c^s) ≤ (a^t+c^t)*(a^s+c^s) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have hh : 1/((a^t+c^t)*(a^s+c^s)) ≤ 1/((b^t+c^t)*(b^s+c^s)) :=
      one_div_le_one_div_of_le Db hd
    exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h1)) (sub_nonneg.mpr hh)

theorem solution (a b c s t : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hs : 0≤s) (hst : s≤t) :
    a^s/(b^s+c^s)+b^s/(c^s+a^s)+c^s/(a^s+b^s) ≤
    a^t/(b^t+c^t)+b^t/(c^t+a^t)+c^t/(a^t+b^t) := by
  have h1 := term a b c s t ha hb hc hs hst
  have h2 := term b c a s t hb hc ha hs hst
  have h3 := term c a b s t hc ha hb hs hst
  rw [Real.rpow_sub ha,Real.rpow_sub hb] at h1
  rw [Real.rpow_sub hb,Real.rpow_sub hc] at h2
  rw [Real.rpow_sub hc,Real.rpow_sub ha] at h3
  have hstep (u v : ℝ) (hu : 0<u) (hv : 0<v) :
      u^s*v^s*(u^t/u^s-v^t/v^s)=u^t*v^s-u^s*v^t := by
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hu s), ne_of_gt (Real.rpow_pos_of_pos hv s)]
  rw [hstep a b ha hb] at h1
  rw [hstep b c hb hc] at h2
  rw [hstep c a hc ha] at h3
  have localGap (u v w : ℝ) (hv : 0<v) (hw : 0<w) :
      u^t/(v^t+w^t)-u^s/(v^s+w^s) =
      (u^t*v^s-u^s*v^t)/((v^t+w^t)*(v^s+w^s))-
      (w^t*u^s-w^s*u^t)/((v^t+w^t)*(v^s+w^s)) := by
    field_simp [ne_of_gt (show 0<v^t+w^t by positivity), ne_of_gt (show 0<v^s+w^s by positivity)]
    ring
  have hs1 := localGap a b c hb hc
  have hs2 := localGap b c a hc ha
  have hs3 := localGap c a b ha hb
  have dist (z d e : ℝ) : z*(1/d-1/e)=z/d-z/e := by ring
  rw [dist] at h1 h2 h3
  simp only [add_comm (c^t) (a^t),add_comm (c^s) (a^s),add_comm (c^t) (b^t),add_comm (c^s) (b^s),
      add_comm (b^t) (a^t),add_comm (b^s) (a^s)] at h1 h2 h3 hs1 hs2 hs3 ⊢
  linarith
#print axioms solution
end LeanMathProofs.Range0101_0150.N0124
