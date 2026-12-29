import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- C. Chesneau, AMSJ 14 (2025), 405–415, Theorem 3.2, pp.410–411,
https://doi.org/10.37418/amsj.14.4.5. Convex negative-value and concave
positive-value regions. The source assumes the relevant regions are
intervals; here the domain is explicitly the convex set of g's convexity. -/
namespace LeanMathProofs.Range0301_0350.N0350
open Set
noncomputable def sig (x : ℝ) : ℝ := Real.exp x / (1+Real.exp x)

private theorem sig_deriv (x : ℝ) : HasDerivAt sig (Real.exp x/(1+Real.exp x)^2) x := by
  have H := (Real.hasDerivAt_exp x).div ((Real.hasDerivAt_exp x).const_add 1)
    (show 1+Real.exp x ≠ 0 by positivity)
  convert H using 1
  field_simp; ring

private theorem sig_deriv2 (x : ℝ) :
    HasDerivAt (fun t => Real.exp t/(1+Real.exp t)^2)
      (Real.exp x*(1-Real.exp x)/(1+Real.exp x)^3) x := by
  have H := (Real.hasDerivAt_exp x).div (((Real.hasDerivAt_exp x).const_add 1).pow 2)
    (show (1+Real.exp x)^2 ≠ 0 by positivity)
  convert H using 1
  field_simp; ring

private theorem sig_mono : Monotone sig := by
  intro x y hxy
  unfold sig
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have H := Real.exp_le_exp.mpr hxy
  nlinarith

private theorem sig_conv : ConvexOn ℝ (Iic 0) sig := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Iic 0)
    (fun x _ => (sig_deriv x).continuousAt.continuousWithinAt)
    (fun x _ => (sig_deriv x).hasDerivWithinAt)
    (fun x _ => (sig_deriv2 x).hasDerivWithinAt)
  intro x hx
  have H : x≤0 := show x ∈ Iic 0 from interior_subset hx
  have h : Real.exp x ≤ 1 := by simpa using Real.exp_le_exp.mpr H
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr h)) (by positivity)

private theorem sig_conc : ConcaveOn ℝ (Ici 0) sig := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici 0)
    (fun x _ => (sig_deriv x).continuousAt.continuousWithinAt)
    (fun x _ => (sig_deriv x).hasDerivWithinAt)
    (fun x _ => (sig_deriv2 x).hasDerivWithinAt)
  intro x hx
  have H : 0≤x := show x ∈ Ici 0 from interior_subset hx
  have h : 1 ≤ Real.exp x := by simpa using Real.exp_le_exp.mpr H
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr h)) (by positivity)

theorem solution (s : Set ℝ) (g : ℝ → ℝ) :
    ((ConvexOn ℝ s g ∧ ∀ x∈s, g x≤0) → ConvexOn ℝ s (sig ∘ g)) ∧
    ((ConcaveOn ℝ s g ∧ ∀ x∈s, 0≤g x) → ConcaveOn ℝ s (sig ∘ g)) := by
  constructor
  · rintro ⟨hg,h⟩
    refine ⟨hg.1,?_⟩
    intro x hx y hy a b ha hb hab
    exact (sig_mono (hg.2 hx hy ha hb hab)).trans (sig_conv.2 (h x hx) (h y hy) ha hb hab)
  · rintro ⟨hg,h⟩
    refine ⟨hg.1,?_⟩
    intro x hx y hy a b ha hb hab
    exact (sig_conc.2 (h x hx) (h y hy) ha hb hab).trans (sig_mono (hg.2 hx hy ha hb hab))
#print axioms solution
end LeanMathProofs.Range0301_0350.N0350
