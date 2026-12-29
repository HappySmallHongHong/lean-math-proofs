import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
/- DOI 10.7153/jmi-2026-20-37, Lemma 2, Eqs.(10),(11), pp.616–617. -/
namespace LeanMathProofs.Range0451_0500.N0499
open Real Set
private theorem pos_of_deriv {f g : ℝ→ℝ} {b : ℝ} (hb : 0<b)
    (h0 : f 0=0) (hd : ∀ x∈Icc 0 b, HasDerivAt f (g x) x)
    (hp : ∀ x∈Ioo 0 b, 0<g x) : 0<f b := by
  have hm : StrictMonoOn f (Icc 0 b) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => by rw [interior_Icc] at hx; exact (hd x ⟨hx.1.le,hx.2.le⟩).hasDerivWithinAt)
      (fun x hx => by rw [interior_Icc] at hx; exact hp x hx)
  have h := hm (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb
  rwa [h0] at h

noncomputable def L (z t : ℝ) := log (1+t/z)
private theorem dL {z t : ℝ} (hz : 0<z) (ht : 0≤t) :
    HasDerivAt (L z) (1/(z+t)) t := by
  unfold L
  have h1 : 0<1+t/z := by positivity
  convert (((hasDerivAt_id t).div_const z).const_add 1).log h1.ne' using 1
  simp only [id_eq]
  field_simp [hz.ne',h1.ne',show z+t≠0 by positivity]

theorem solution {t β k : ℝ} (ht : 0<t) (hk : 0<k+β) :
    t/log (1+t/(k+β))-k >
      ((k+1)*log (1+t/(k+1+β))-k*log (1+t/(k+β)))/
      (log (1+t/(k+β))-log (1+t/(k+1+β))) := by
  let z := k+β
  have hz : 0<z := hk
  let h : ℝ→ℝ := fun x => (z+x)^2*L z x-(z+1+x)^2*L (z+1) x+x
  let h1 : ℝ→ℝ := fun x => 2*(z+x)*L z x-2*(z+1+x)*L (z+1) x
  let h2 : ℝ→ℝ := fun x => 2*L z x-2*L (z+1) x
  let g : ℝ→ℝ := fun x => x*(L z x-L (z+1) x)-L z x*L (z+1) x
  let g1 : ℝ→ℝ := fun x => h x/((z+x)*(z+1+x))
  have dh (x : ℝ) (hx : 0≤x) : HasDerivAt h (h1 x) x := by
    have d1 := dL hz hx
    have d2 := dL (show 0<z+1 by linarith) hx
    unfold h h1
    convert ((((hasDerivAt_id x).const_add z).pow 2).mul d1).sub
      ((((hasDerivAt_id x).const_add (z+1)).pow 2).mul d2) |>.add (hasDerivAt_id x) using 1
    simp only [id_eq]
    field_simp [show z+x≠0 by positivity,show z+1+x≠0 by positivity]
    ring
  have dh1 (x : ℝ) (hx : 0≤x) : HasDerivAt h1 (h2 x) x := by
    unfold h1 h2
    convert (((((hasDerivAt_id x).const_add z).const_mul 2).mul (dL hz hx)).sub
      ((((hasDerivAt_id x).const_add (z+1)).const_mul 2).mul (dL (show 0<z+1 by linarith) hx))) using 1
    simp only [id_eq]
    field_simp [show z+x≠0 by positivity,show z+1+x≠0 by positivity]
  have dg (x : ℝ) (hx : 0≤x) : HasDerivAt g (g1 x) x := by
    have d1 := dL hz hx
    have d2 := dL (show 0<z+1 by linarith) hx
    unfold g g1 h
    convert ((hasDerivAt_id x).mul (d1.sub d2)).sub (d1.mul d2) using 1
    simp only [id_eq]
    field_simp [show z+x≠0 by positivity,show z+1+x≠0 by positivity]
    ring
  have hL (x : ℝ) (hx : 0<x) : L (z+1) x<L z x := by
    unfold L
    apply log_lt_log
    · positivity
    · apply add_lt_add_left
      exact div_lt_div_of_pos_left hx hz (by linarith)
  have hp1 (x : ℝ) (hx : 0<x) : 0<h1 x :=
    pos_of_deriv hx (by simp [h1,L]) (fun y hy => dh1 y hy.1)
      (fun y hy => by unfold h2; linarith [hL y hy.1])
  have hp2 (x : ℝ) (hx : 0<x) : 0<h x :=
    pos_of_deriv hx (by simp [h,L]) (fun y hy => dh y hy.1) (fun y hy=>hp1 y hy.1)
  have hg := pos_of_deriv ht (by simp [g,L]) (fun y hy => dg y hy.1) (fun y hy => by
    have h := hp2 y hy.1
    have h0 := hy.1
    unfold g1
    positivity)
  have hLt : 0<L z t := log_pos (by linarith [div_pos ht hz])
  have hdiff : 0<L z t-L (z+1) t := sub_pos.mpr (hL t ht)
  have hs : k+1+β=z+1 := by dsimp [z]; ring
  rw [hs]
  change t/L z t-k > ((k+1)*L (z+1) t-k*L z t)/(L z t-L (z+1) t)
  apply (div_lt_iff₀ hdiff).mpr
  have he := (lt_div_iff₀ hLt).2 (show ((k+1)*L (z+1) t-k*L z t + k*(L z t-L (z+1) t))*L z t < t*(L z t-L (z+1) t) by
    dsimp [g] at hg
    nlinarith)
  have hEq : (t/L z t-k)*(L z t-L (z+1) t) =
      t*(L z t-L (z+1) t)/L z t-k*(L z t-L (z+1) t) := by ring
  rw [hEq]
  linarith
#print axioms solution
end LeanMathProofs.Range0451_0500.N0499
