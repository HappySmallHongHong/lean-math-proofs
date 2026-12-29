import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
/- DOI 10.7153/jmi-2026-20-37, Lemma 1, Eqs.(3),(4), pp.614–615. -/
namespace LeanMathProofs.Range0451_0500.N0500
open Real Set
private theorem pos_of_deriv {f g : ℝ→ℝ} {a b : ℝ} (hab : a<b)
    (h0 : f a=0) (hd : ∀ x∈Icc a b, HasDerivAt f (g x) x)
    (hp : ∀ x∈Ioo a b, 0<g x) : 0<f b := by
  have hm : StrictMonoOn f (Icc a b) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => by rw [interior_Icc] at hx; exact (hd x ⟨hx.1.le,hx.2.le⟩).hasDerivWithinAt)
      (fun x hx => by rw [interior_Icc] at hx; exact hp x hx)
  have h := hm (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  rwa [h0] at h

private theorem log_lower {u : ℝ} (hu : 0<u) : 2*u/(2+u)<log (1+u) := by
  let f : ℝ→ℝ := fun x => log (1+x)-2*x/(2+x)
  let g : ℝ→ℝ := fun x => x^2/((1+x)*(2+x)^2)
  have hd (x : ℝ) (hx : x∈Icc 0 u) : HasDerivAt f (g x) x := by
    have h1 : 1+x≠0 := by linarith [hx.1]
    have h2 : 2+x≠0 := by linarith [hx.1]
    unfold f g
    convert (((hasDerivAt_id x).const_add 1).log h1).sub
      (((hasDerivAt_id x).const_mul 2).div ((hasDerivAt_id x).const_add 2) h2) using 1
    simp only [id_eq]
    field_simp [h1,h2]
    ring
  have hf := pos_of_deriv hu (by norm_num [f]) hd (fun x hx => by
    have h1 : 0<1+x := by linarith [hx.1]
    have h2 : 0<2+x := by linarith [hx.1]
    have hx0 : 0<x := hx.1
    dsimp [g]
    positivity)
  dsimp [f] at hf
  linarith

private theorem log_upper {u : ℝ} (hu : 0<u) : log (1+u)<u/sqrt (1+u) := by
  let r := sqrt (1+u)
  have hU : 0≤1+u := by linarith
  have hr : 0<r := sqrt_pos.2 (by linarith)
  have hrsq : r^2=1+u := sq_sqrt hU
  have hr1 : 1<r := by nlinarith
  let f : ℝ→ℝ := fun x => x-1/x-2*log x
  let g : ℝ→ℝ := fun x => (x-1)^2/x^2
  have hd (x : ℝ) (hx : x∈Icc 1 r) : HasDerivAt f (g x) x := by
    have h : x≠0 := by linarith [hx.1]
    unfold f g
    convert ((hasDerivAt_id x).sub ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id x) h)).sub
      ((hasDerivAt_log h).const_mul 2) using 1
    simp only [id_eq]
    field_simp [h]
    ring
  have hf := pos_of_deriv hr1 (by norm_num [f]) hd (fun x hx => by
    have hx1 : 0<x-1 := sub_pos.mpr hx.1
    have hx2 : 0<x := by linarith [hx.1]
    unfold g
    positivity)
  have hlog : log (1+u)=2*log r := by rw [← hrsq,log_pow]; norm_num
  rw [hlog]
  dsimp [f] at hf
  have h : r-1/r=u/r := by field_simp [hr.ne']; nlinarith
  linarith

noncomputable def h (a b t : ℝ) := a/log (1+a/(t+b))-t

theorem solution {a b : ℝ} (ha : 0<a) :
    StrictMonoOn (h a b) (Ioi (-b)) ∧ ∀ t>-b, h a b t<a/2+b := by
  have hd (t : ℝ) (ht : -b<t) :
      HasDerivAt (h a b) (a^2/((t+b)*(t+b+a)*(log (1+a/(t+b)))^2)-1) t := by
    have hz : 0<t+b := by linarith
    have hp : 0<a/(t+b) := div_pos ha hz
    have h1 : 0<1+a/(t+b) := by linarith
    have hl : 0<log (1+a/(t+b)) := log_pos (by linarith)
    unfold h
    have hd0 := (((hasDerivAt_const t a).div ((hasDerivAt_id t).add_const b) hz.ne').const_add 1).log h1.ne'
    have hd1 : HasDerivAt (fun t : ℝ => log (1+a/(t+b))) (-a/((t+b)*(t+b+a))) t := by
      convert hd0 using 1
      simp only [id_eq,zero_mul,one_mul,zero_sub,one_div]
      field_simp [hz.ne', h1.ne',show t+b+a≠0 by linarith]
      ring
    convert ((hasDerivAt_const t a).div hd1 hl.ne').sub (hasDerivAt_id t) using 1
    simp only [id_eq, zero_mul, one_mul, zero_sub, one_div]
    field_simp [hz.ne',h1.ne',hl.ne',show t+b+a≠0 by linarith]
    ring
  have dpos (t : ℝ) (ht : -b<t) :
      0 < a^2/((t+b)*(t+b+a)*(log (1+a/(t+b)))^2)-1 := by
    let z := t+b
    have hz : 0<z := by dsimp [z]; linarith
    have hu : 0<a/z := div_pos ha hz
    have hL := log_upper hu
    have hlog : 0<log (1+a/z) := log_pos (by linarith)
    have hS : 0<sqrt (1+a/z) := sqrt_pos.2 (by linarith)
    have hL' := (lt_div_iff₀ hS).mp hL
    have hs : (sqrt (1+a/z))^2=1+a/z := sq_sqrt (by linarith)
    have hsq : (log (1+a/z)*sqrt (1+a/z))^2<(a/z)^2 :=
      pow_lt_pow_left₀ hL' (mul_nonneg hlog.le hS.le) (by norm_num : (2:ℕ)≠0)
    have hh : z*(z+a)*(log (1+a/z))^2<a^2 := by
      rw [mul_pow,hs] at hsq
      have hsq' := mul_lt_mul_of_pos_right hsq (show 0<z^2 by positivity)
      have hh1 : (log (1+a/z))^2*(1+a/z)*z^2=z*(z+a)*(log (1+a/z))^2 := by field_simp [hz.ne']; ring
      have hh2 : (a/z)^2*z^2=a^2 := by field_simp
      rw [hh1,hh2] at hsq'
      exact hsq'
    apply sub_pos.mpr
    change 1<a^2/(z*(z+a)*(log (1+a/z))^2)
    apply (lt_div_iff₀ (by positivity)).mpr
    simpa using hh
  constructor
  · apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi (-b))
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [isOpen_Ioi.interior_eq] at ht
      exact (hd t ht).hasDerivWithinAt
    · intro t ht
      rw [isOpen_Ioi.interior_eq] at ht
      exact dpos t ht
  · intro t ht
    let z := t+b
    have hz : 0<z := by dsimp [z]; linarith
    have hu : 0<a/z := div_pos ha hz
    have hlog : 0<log (1+a/z) := log_pos (by linarith)
    have hp := log_lower hu
    have hp' : a/(a/2+z)<log (1+a/z) := by
      convert hp using 1
      field_simp [hz.ne',show a/2+z≠0 by linarith,show 2+a/z≠0 by linarith]
      ring
    have hn := (div_lt_iff₀ (by linarith : 0<a/2+z)).mp hp'
    have hn2 := (div_lt_iff₀ hlog).mpr (show a<(a/2+t+b)*log (1+a/(t+b)) by dsimp [z] at hn; linarith)
    unfold h
    linarith
#print axioms solution
end LeanMathProofs.Range0451_0500.N0500
