import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic
/- Lahwate, Ighachane, El Moutawakil, DOI 10.7153/jmi-2026-20-55,
   Theorem 2.8, p.935. Counterexample and sufficient positive-endpoint repair. -/
namespace LeanMathProofs.Corrections.C0033
open Real Set
noncomputable def ratio (f h : ℝ→ℝ) (u v t : ℝ) :=
    (f u)^(h (1-t))*(f v)^(h t)/f ((1-t)*u+t*v)

theorem counterexample :
    let f : ℝ→ℝ := fun _=>1/4
    let h : ℝ→ℝ := fun t=>t/2
    (∀ t≥0,0≤h t) ∧
    (∀ a≥0,∀ b≥0,h a+h b≤h (a+b)) ∧
    (∀ a≥0,∀ b≥0,h a*h b≤h (a*b)) ∧
    (∀ u v : ℝ,∀ t∈Icc 0 1, f ((1-t)*u+t*v)≤(f u)^(h (1-t))*(f v)^(h t)) ∧
    ratio f h 1 2 (1/2) > (ratio f h 1 2 (1/2))^(h ((1-1/2)/(1-1/2))) := by
  dsimp
  have hp : (1/4:ℝ)^(1/2:ℝ)=1/2 := by rw [← sqrt_eq_rpow]; norm_num
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t ht; positivity
  · intros; ring_nf; rfl
  · intro a ha b hb
    nlinarith [mul_nonneg ha hb]
  · intro u v t ht
    rw [← rpow_add (by norm_num : (0:ℝ)<1/4),show (1-t)/2+t/2=1/2 by ring,hp]
    norm_num
  · unfold ratio
    simp only
    rw [← rpow_add (by norm_num : (0:ℝ)<1/4),show ((1-(1/2:ℝ))/2+1/2/2)=1/2 by norm_num,hp]
    norm_num [← sqrt_eq_rpow]
    have H : sqrt 2<2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤2),sqrt_nonneg 2]
    exact H

private noncomputable def gap (g h : ℝ→ℝ) (u v t : ℝ) := h (1-t)*g u+h t*g v-g ((1-t)*u+t*v)
private theorem lower {J : Set ℝ} (hc : Convex ℝ J)
    {g h : ℝ→ℝ} (hg : ∀ u∈J, ∀ v∈J, ∀ t∈Icc 0 1, g ((1-t)*u+t*v)≤h (1-t)*g u+h t*g v)
    (hadd : ∀ a≥0, ∀ b≥0,h a+h b≤h (a+b))
    (hmul : ∀ a≥0, ∀ b≥0,h a*h b≤h (a*b))
    {u v t s : ℝ} (hu : u∈J) (hv : v∈J) (hgu : 0≤g u) (hgv : 0≤g v)
    (ht : 0<t) (hts : t≤s) (hs : s≤1) :
    h (t/s)*gap g h u v s≤gap g h u v t := by
  let q := t/s
  have hs0 : 0<s := ht.trans_le hts
  have hq : 0≤q := by dsimp [q]; positivity
  have hq1 : q≤1 := (div_le_iff₀ hs0).mpr (by simpa using hts)
  have hz : (1-s)*u+s*v∈J := hc hu hv (sub_nonneg.mpr hs) hs0.le (by ring)
  have H := hg u hu _ hz q ⟨hq,hq1⟩
  have he : q*s=t := by dsimp [q]; field_simp
  have hloc : (1-q)*u+q*((1-s)*u+s*v)=(1-t)*u+t*v := by nlinarith [congrArg (fun z:ℝ=>z*u) he,congrArg (fun z:ℝ=>z*v) he]
  rw [hloc] at H
  have H1 := hmul q hq s hs0.le
  rw [he] at H1
  have H2 := hmul q hq (1-s) (sub_nonneg.mpr hs)
  have H3 := hadd (1-q) (sub_nonneg.mpr hq1) (q*(1-s)) (mul_nonneg hq (sub_nonneg.mpr hs))
  rw [show 1-q+q*(1-s)=1-t by nlinarith] at H3
  have hC : h (1-q)+h q*h (1-s)≤h (1-t) := by linarith
  have C1 := mul_le_mul_of_nonneg_right H1 hgv
  have C2 := mul_le_mul_of_nonneg_right hC hgu
  unfold gap
  change h q*(h (1-s)*g u+h s*g v-g ((1-s)*u+s*v))≤_
  nlinarith

theorem corrected {J : Set ℝ} (hc : Convex ℝ J)
    {f h : ℝ→ℝ} (hfpos : ∀ u∈J,0<f u)
    (hf : ∀ u∈J,∀ v∈J,∀ t∈Icc 0 1, f ((1-t)*u+t*v)≤(f u)^(h (1-t))*(f v)^(h t))
    (hadd : ∀ a≥0, ∀ b≥0,h a+h b≤h (a+b))
    (hmul : ∀ a≥0, ∀ b≥0,h a*h b≤h (a*b))
    {u v t s : ℝ} (hu : u∈J) (hv : v∈J) (hfu : 1≤f u) (hfv : 1≤f v)
    (ht : 0<t) (hts : t≤s) (hs : s<1) :
    (ratio f h u v s)^(h (t/s))≤ratio f h u v t ∧
    (ratio f h u v t)^(h ((1-s)/(1-t)))≤ratio f h u v s := by
  let g z := log (f z)
  have hg : ∀ u∈J,∀ v∈J,∀ t∈Icc 0 1, g ((1-t)*u+t*v)≤h (1-t)*g u+h t*g v := by
    intro a ha b hb q hq
    have hz : (1-q)*a+q*b∈J := hc ha hb (sub_nonneg.mpr hq.2) hq.1 (by ring)
    have H := log_le_log (hfpos _ hz) (hf a ha b hb q hq)
    rw [log_mul (rpow_pos_of_pos (hfpos _ ha) _).ne' (rpow_pos_of_pos (hfpos _ hb) _).ne',log_rpow (hfpos _ ha),log_rpow (hfpos _ hb)] at H
    dsimp [g]
    linarith
  have hgu : 0≤g u := log_nonneg hfu
  have hgv : 0≤g v := log_nonneg hfv
  have h1 := lower hc hg hadd hmul hu hv hgu hgv ht hts hs.le
  have h2 := lower hc hg hadd hmul hv hu hgv hgu (show 0<1-s by linarith) (show 1-s≤1-t by linarith)
    (show 1-t≤1 by linarith)
  have hswap (q : ℝ) : gap g h v u (1-q)=gap g h u v q := by
    unfold gap
    rw [show 1-(1-q)=q by ring,show q*v+(1-q)*u=(1-q)*u+q*v by ring]
    ring
  rw [hswap,hswap] at h2
  have hratio (q : ℝ) (hq : q∈Icc 0 1) : 0<ratio f h u v q := by
    unfold ratio
    exact div_pos (mul_pos (rpow_pos_of_pos (hfpos _ hu) _) (rpow_pos_of_pos (hfpos _ hv) _))
      (hfpos _ (hc hu hv (sub_nonneg.mpr hq.2) hq.1 (by ring)))
  have hlog (q : ℝ) (hq : q∈Icc 0 1) : log (ratio f h u v q)=gap g h u v q := by
    unfold ratio gap g
    have hz : (1-q)*u+q*v∈J := hc hu hv (sub_nonneg.mpr hq.2) hq.1 (by ring)
    rw [log_div (mul_pos (rpow_pos_of_pos (hfpos _ hu) _) (rpow_pos_of_pos (hfpos _ hv) _)).ne'
      (hfpos _ hz).ne',
      log_mul (rpow_pos_of_pos (hfpos _ hu) _).ne' (rpow_pos_of_pos (hfpos _ hv) _).ne',
      log_rpow (hfpos _ hu),log_rpow (hfpos _ hv)]
  have htI : t∈Icc 0 1 := ⟨ht.le,hts.trans hs.le⟩
  have hsI : s∈Icc 0 1 := ⟨ht.le.trans hts,hs.le⟩
  rw [← hlog _ hsI,← hlog _ htI] at h1 h2
  constructor
  · apply (log_le_log_iff (rpow_pos_of_pos (hratio _ hsI) _) (hratio _ htI)).mp
    rw [log_rpow (hratio _ hsI)]
    linarith
  · apply (log_le_log_iff (rpow_pos_of_pos (hratio _ htI) _) (hratio _ hsI)).mp
    rw [log_rpow (hratio _ htI)]
    linarith

/-- The printed two-sided form follows with the additional reciprocal condition. -/
theorem corrected_original_form {J : Set ℝ} (hc : Convex ℝ J)
    {f h : ℝ→ℝ} (hfpos : ∀ u∈J,0<f u)
    (hf : ∀ u∈J,∀ v∈J,∀ t∈Icc 0 1, f ((1-t)*u+t*v)≤(f u)^(h (1-t))*(f v)^(h t))
    (hadd : ∀ a≥0, ∀ b≥0,h a+h b≤h (a+b))
    (hmul : ∀ a≥0, ∀ b≥0,h a*h b≤h (a*b))
    (hnn : ∀ q≥0, 0≤h q)
    (hinv : ∀ q>0, h q*h (1/q)=1)
    {u v t s : ℝ} (hu : u∈J) (hv : v∈J) (hfu : 1≤f u) (hfv : 1≤f v)
    (ht : 0<t) (hts : t≤s) (hs : s<1) :
    (ratio f h u v s)^(h (t/s))≤ratio f h u v t ∧
    ratio f h u v t≤(ratio f h u v s)^(h ((1-t)/(1-s))) := by
  obtain ⟨hl,hr⟩ := corrected hc hfpos hf hadd hmul hu hv hfu hfv ht hts hs
  refine ⟨hl,?_⟩
  have hq0 : 0<(1-s)/(1-t) := div_pos (by linarith) (by linarith)
  have hr0 (q : ℝ) (hq : q∈Icc 0 1) : 0≤ratio f h u v q := by
    have hz : (1-q)*u+q*v∈J := hc hu hv (sub_nonneg.mpr hq.2) hq.1 (by ring)
    unfold ratio
    exact (div_pos (mul_pos (rpow_pos_of_pos (hfpos _ hu) _) (rpow_pos_of_pos (hfpos _ hv) _)) (hfpos _ hz)).le
  have ht0 := hr0 t ⟨ht.le,hts.trans hs.le⟩
  have he : 1/((1-s)/(1-t))=(1-t)/(1-s) := by field_simp
  have H := hinv _ hq0
  rw [he] at H
  have H2 := rpow_le_rpow (rpow_nonneg ht0 _) hr (hnn ((1-t)/(1-s)) (div_nonneg (by linarith) (by linarith)))
  rw [← rpow_mul ht0,H,rpow_one] at H2
  exact H2
#print axioms corrected_original_form
#print axioms counterexample
#print axioms corrected
end LeanMathProofs.Corrections.C0033
