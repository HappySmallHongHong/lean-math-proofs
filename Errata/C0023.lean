import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic
/- Gao–Hou, OAM19 (2025), Corollary2.16 p39, DOI 10.7153/oam-2025-19-03.
 The claimed reverse implication fails even in the scalar C*-algebra ℂ at x=0.
 The forward implication follows for every convex function symmetric about λ/2. -/
namespace LeanMathProofs.Corrections.C0023
open Set
open scoped ComplexConjugate
noncomputable def radius (l s : ℝ) (x : ℂ) : ℝ :=
  sSup {r : ℝ | ∃ z : ℂ, ‖z‖=1 ∧ r=‖(s:ℂ)*z*x+((l-s:ℝ):ℂ)*conj z*conj x‖}
theorem zero_radius (l s : ℝ) : radius l s 0 = 0 := by
  unfold radius
  have he : {r : ℝ | ∃ z : ℂ, ‖z‖=1 ∧ r=‖(s:ℂ)*z*0+((l-s:ℝ):ℂ)*conj z*conj 0‖} = {0} := by
    ext r
    simp only [mem_setOf_eq, mul_zero,map_zero,zero_add,norm_zero,mem_singleton_iff]
    exact ⟨fun ⟨_,_,h⟩ => h,fun h=>⟨1,by simp,h⟩⟩
  rw [he,csSup_singleton]
theorem reverse_counterexample :
    (0:ℝ) ∈ Icc 0 2 ∧ (1:ℝ) ∈ Icc 0 2 ∧
    radius 2 0 0 ≤ radius 2 1 0 ∧ ¬ |(0:ℝ)-2/2| ≤ |(1:ℝ)-2/2| := by
  rw [zero_radius,zero_radius]
  norm_num
theorem valid_direction (F : ℝ → ℝ) (l : ℝ)
    (hc : ConvexOn ℝ (Icc 0 l) F)
    (hsym : ∀ t∈Icc 0 l,F t=F (l-t))
    (s t : ℝ) (_hs : s∈Icc 0 l) (ht : t∈Icc 0 l)
    (hd : |s-l/2|≤|t-l/2|) : F s≤F t := by
  have htr : l-t∈Icc 0 l := ⟨sub_nonneg.mpr ht.2,by linarith [ht.1]⟩
  have htf := hsym t ht
  by_cases ht' : l/2 ≤ t
  · rw [abs_of_nonneg (sub_nonneg.mpr ht'),abs_le] at hd
    have hlow : l-t≤s := by linarith [hd.1]
    have hhigh : s≤t := by linarith [hd.2]
    by_cases he : l-t=t
    · have hst : s=t := by linarith
      rw [hst]
    · have hlt : l-t<t := lt_of_le_of_ne (by linarith) he
      let p := (t-s)/(t-(l-t))
      let q := (s-(l-t))/(t-(l-t))
      have hp : 0≤p := div_nonneg (sub_nonneg.mpr hhigh) (sub_nonneg.mpr hlt.le)
      have hq : 0≤q := div_nonneg (sub_nonneg.mpr hlow) (sub_nonneg.mpr hlt.le)
      have hpq : p+q=1 := by
        dsimp [p,q]
        field_simp [ne_of_gt (sub_pos.mpr hlt)]
      have hpoint : p*(l-t)+q*t=s := by
        dsimp [p,q]
        field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
      have h := hc.2 htr ht hp hq hpq
      simp only [smul_eq_mul] at h
      rw [hpoint,← htf,← add_mul,hpq,one_mul] at h
      exact h
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge ht')),abs_le] at hd
    have hlow : t≤s := by linarith [hd.1]
    have hhigh : s≤l-t := by linarith [hd.2]
    have hlt : t<l-t := by linarith
    let p := ((l-t)-s)/((l-t)-t)
    let q := (s-t)/((l-t)-t)
    have hp : 0≤p := div_nonneg (sub_nonneg.mpr hhigh) (sub_nonneg.mpr hlt.le)
    have hq : 0≤q := div_nonneg (sub_nonneg.mpr hlow) (sub_nonneg.mpr hlt.le)
    have hpq : p+q=1 := by
      dsimp [p,q]
      field_simp [ne_of_gt (sub_pos.mpr hlt)]
    have hpoint : p*t+q*(l-t)=s := by
      dsimp [p,q]
      field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
    have h := hc.2 ht htr hp hq hpq
    simp only [smul_eq_mul] at h
    rw [hpoint,← htf,← add_mul,hpq,one_mul] at h
    exact h
end LeanMathProofs.Corrections.C0023
#print axioms LeanMathProofs.Corrections.C0023.reverse_counterexample
#print axioms LeanMathProofs.Corrections.C0023.valid_direction
