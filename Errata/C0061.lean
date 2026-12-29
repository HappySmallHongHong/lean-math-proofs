import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic
/- DOI 10.7153/jmi-2026-20-16, Theorem 2.5(i), p.253–254.
   Printed strong coefficient is false; this companion is not a new main module. -/
namespace LeanMathProofs.Corrections.C0061
open Set Real

theorem counterexample :
    ConvexOn ℝ (Icc 0 1) (fun t : ℝ => 1-t) ∧
    (∀ t∈Icc (0:ℝ) 1, 0≤1-t) ∧
    AntitoneOn (fun t : ℝ => 1-t) (Icc 0 1) ∧
    (0:ℝ)<1/4 ∧ (1/4:ℝ)<1/2 ∧ (1/2:ℝ)≤1/2 ∧
    (1:ℕ)≥1 ∧
    (1-(1-(1/4:ℝ))) / (1-(1-(1/2:ℝ))) <
      ((1/4:ℝ)*(1-1/4))/((1/2:ℝ)*(1-1/2)) := by
  refine ⟨⟨convex_Icc 0 1, ?_⟩, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    nlinarith
  · intro t ht
    exact sub_nonneg.mpr ht.2
  · intro x hx y hy hxy
    change 1-y ≤ 1-x; linarith

theorem corrected {f : ℝ→ℝ} (hf : ConvexOn ℝ (Icc 0 1) f)
    (hn : ∀ x∈Icc (0:ℝ) 1, 0≤f x) (m : ℕ) (hm : 1≤m)
    {a b : ℝ} (ha : 0<a) (hab : a≤b) (hb : b≤1)
    (hgap : 0<(f 0)^m-(f b)^m) :
    a/b ≤ ((f 0)^m-(f a)^m)/((f 0)^m-(f b)^m) := by
  have hp : ConvexOn ℝ (Ici 0) (fun x : ℝ => x^m) := by
    simpa only [rpow_natCast] using (convexOn_rpow (show (1:ℝ)≤m by exact_mod_cast hm))
  have hcomp : ConvexOn ℝ (Icc 0 1) (fun x => (f x)^m) := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy c d hc hd hcd
    have h1 := hf.2 hx hy hc hd hcd
    have hxy := hf.1 hx hy hc hd hcd
    simp only [smul_eq_mul] at h1 hxy ⊢
    have h2 := pow_le_pow_left₀ (hn _ hxy) h1 m
    exact h2.trans (hp.2 (hn x hx) (hn y hy) hc hd hcd)
  have hb' : 0<b := ha.trans_le hab
  let u := a/b
  have hu : 0≤u := div_nonneg ha.le hb'.le
  have hu1 : u≤1 := (div_le_iff₀ hb').mpr (by simpa using hab)
  have h := hcomp.2 (show (0:ℝ)∈Icc 0 1 by norm_num) (show b∈Icc 0 1 from ⟨hb'.le,hb⟩)
    (sub_nonneg.mpr hu1) hu (by ring : 1-u+u=1)
  simp only [smul_eq_mul,mul_zero,zero_add] at h
  have harg : u*b=a := by dsimp [u]; field_simp
  rw [harg] at h
  apply (le_div_iff₀ hgap).mpr
  change u*((f 0)^m-(f b)^m) ≤ (f 0)^m-(f a)^m
  linarith
theorem affine_sharp {a b : ℝ} (_hb : b ≠ 0) :
    ((1:ℝ)-(1-a))/((1:ℝ)-(1-b))=a/b := by
  have h1 : (1:ℝ)-(1-a)=a := by ring
  have h2 : (1:ℝ)-(1-b)=b := by ring
  rw [h1,h2]
#print axioms counterexample
#print axioms corrected
#print axioms affine_sharp
end LeanMathProofs.Corrections.C0061
