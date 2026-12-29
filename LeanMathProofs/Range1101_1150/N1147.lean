import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
/- Mishra–Swaminathan, MIA29 (2026), Theorem4 p232 Eqs24–25.
 DOI 10.7153/mia-2026-29-13. Exact normalized generalized polylogarithm
 series (Eq2), on positive parameters and real x∈(0,1). -/
namespace LeanMathProofs.Range1101_1150.N1147
open Real
noncomputable def coeff (a p:ℝ) (k:ℕ):ℝ:=((1+a)/((k:ℝ)+1+a))^p
noncomputable def term (a b p q x:ℝ) (k:ℕ):ℝ:=coeff a p k*coeff b q k*x^(k+1)
noncomputable def phi (a b p q x:ℝ):ℝ:=∑' k:ℕ,term a b p q x k
private theorem coeff_le (a p:ℝ) (ha:0<a) (hp:0≤p) (k:ℕ):0≤coeff a p k∧coeff a p k≤1:=by
  unfold coeff
  have H:0<(k:ℝ)+1+a:=by positivity
  have H':(1+a)/((k:ℝ)+1+a)≤1:=(div_le_one H).mpr (by
    have hk:0≤(k:ℝ):=by positivity
    linarith)
  exact ⟨rpow_nonneg (by positivity) _,by simpa using rpow_le_rpow (by positivity:0≤(1+a)/((k:ℝ)+1+a)) H' hp⟩
private theorem term_bounds (a b p q x:ℝ) (ha:0<a) (hb:0<b) (hp:0≤p) (hq:0≤q) (hx:0<x) (k:ℕ):
    0≤term a b p q x k∧term a b p q x k≤x^(k+1):=by
  obtain ⟨A,A'⟩:=coeff_le a p ha hp k
  obtain ⟨B,B'⟩:=coeff_le b q hb hq k
  unfold term
  exact ⟨by positivity,by
    have H:=mul_le_mul A' B' B (by norm_num:0≤(1:ℝ))
    simpa using mul_le_mul_of_nonneg_right H (by positivity:0≤x^(k+1))⟩
private theorem terms_sum (a b p q x:ℝ) (ha:0<a) (hb:0<b) (hp:0≤p) (hq:0≤q) (hx:0<x) (hx1:x<1):
    Summable (term a b p q x):=by
  apply Summable.of_nonneg_of_le (fun k=>(term_bounds a b p q x ha hb hp hq hx k).1)
    (fun k=>(term_bounds a b p q x ha hb hp hq hx k).2)
  simpa only [pow_succ] using (summable_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs,abs_of_pos hx])).mul_right x

private theorem one_side (a b p q x:ℝ) (ha:0<a) (hb:0<b) (hp:0<p) (hq:0<q) (hx:0<x) (hx1:x<1):
    phi a b p q x*phi a b p (q+2) x≥(phi a b p (q+1) x)^2 := by
  let A:=term a b p q x
  let B:=term a b p (q+1) x
  let C:=term a b p (q+2) x
  have HA:=terms_sum a b p q x ha hb hp.le hq.le hx hx1
  have HB:=terms_sum a b p (q+1) x ha hb hp.le (by linarith) hx hx1
  have HC:=terms_sum a b p (q+2) x ha hb hp.le (by linarith) hx hx1
  have E (k:ℕ):B k^2=A k*C k:=by
    dsimp [A,B,C,term,coeff]
    have h:0<(1+b)/((k:ℝ)+1+b):=by positivity
    rw [rpow_add h,rpow_one,rpow_add h,rpow_two]
    ring
  have HH (s:Finset ℕ): (∑ k∈s,B k)^2≤(∑ k∈s,A k)*(∑ k∈s,C k):=
    Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s (fun k _=>(term_bounds a b p q x ha hb hp.le hq.le hx k).1)
      (fun k _=>(term_bounds a b p (q+2) x ha hb hp.le (by linarith) hx k).1) (fun k _=>E k)
  exact le_of_tendsto_of_tendsto (HB.hasSum.pow 2) (Filter.Tendsto.mul HA.hasSum HC.hasSum) (Filter.Eventually.of_forall HH)
theorem solution (a b p q x:ℝ) (ha:0<a) (hb:0<b) (hp:0<p) (hq:0<q) (hx:0<x) (hx1:x<1):
    phi a b p q x*phi a b p (q+2) x≥(phi a b p (q+1) x)^2 ∧
    phi a b p q x*phi a b (p+2) q x≥(phi a b (p+1) q x)^2 :=by
  refine ⟨one_side a b p q x ha hb hp hq hx hx1,?_⟩
  have H:=one_side b a q p x hb ha hq hp hx hx1
  have E (p q:ℝ):phi b a q p x=phi a b p q x:=by unfold phi;congr 1;funext k;unfold term;ring
  simpa only [E] using H
#print axioms solution
end LeanMathProofs.Range1101_1150.N1147
