import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
/- Mishra–Swaminathan, MIA29 (2026), Corollary4 p229 Eq22.
 DOI 10.7153/mia-2026-29-13. Exact normalized generalized polylogarithm
 series (Eq2), on positive parameters and real x∈(0,1). -/
namespace LeanMathProofs.Range1101_1150.N1146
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
theorem solution (a b p q x:ℝ) (ha:1<a) (hb:1<b) (hp:0<p) (hq:0<q) (hx:0<x) (hx1:x<1):
    x≤phi a b p q x ∧ phi a b p q x≤(1+a)^p*(1+b)^q*x/(1-x):=by
  have A:0<a:=by linarith
  have B:0<b:=by linarith
  have S:=terms_sum a b p q x A B hp.le hq.le hx hx1
  have H:term a b p q x 0=x:=by norm_num [term,coeff];rw [show 1+a=1+a by rfl];simp [show 1+a≠0 by positivity,show 1+b≠0 by positivity]
  have G:Summable (fun k:ℕ=>x^(k+1)):=by
    simpa only [pow_succ] using (summable_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs,abs_of_pos hx])).mul_right x
  have U:phi a b p q x≤x/(1-x):=by
    unfold phi
    have K:=S.tsum_le_tsum (fun k=>(term_bounds a b p q x A B hp.le hq.le hx k).2) G
    rw [show (fun k:ℕ=>x^(k+1))=fun k=>x^k*x by funext k;rw [pow_succ],tsum_mul_right,tsum_geometric_of_lt_one hx.le hx1] at K
    simpa [div_eq_mul_inv,mul_comm] using K
  have a1:1≤(1+a)^p:=one_le_rpow (by linarith) hp.le
  have b1:1≤(1+b)^q:=one_le_rpow (by linarith) hq.le
  constructor
  · calc
      x=term a b p q x 0:=H.symm
      _≤phi a b p q x:=S.le_tsum 0 (fun k hk=>(term_bounds a b p q x A B hp.le hq.le hx k).1)
  · apply U.trans
    have H:=mul_le_mul a1 b1 (by norm_num:0≤(1:ℝ)) (by positivity:0≤(1+a)^p)
    apply (div_le_div_iff_of_pos_right (sub_pos.mpr hx1)).mpr
    simpa using mul_le_mul_of_nonneg_right H hx.le
#print axioms solution
end LeanMathProofs.Range1101_1150.N1146
