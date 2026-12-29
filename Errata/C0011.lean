import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/- C. Chesneau, "On inequalities related to generalized sigmoid functions",
   Advances in Mathematics: Scientific Journal 14(4), 405–415 (2025),
   DOI 10.37418/amsj.14.4.5, Theorem 3.1, p.410.
   Independent counterexample to the stated all-real subadditivity.
   Separate same-sign non-strict corrections are proved below. -/
namespace LeanMathProofs.Corrections.C0011
open Set
noncomputable section

def sig (g : ℝ → ℝ) (x : ℝ) : ℝ := Real.exp (g x) / (1 + Real.exp (g x))

def badg (x : ℝ) : ℝ := -x^2

theorem counterexample_condition (x : ℝ) :
    Real.exp (badg x) + 1 - x * deriv badg x > 0 := by
  have h : HasDerivAt badg (-2*x) x := by
    convert ((hasDerivAt_id x).pow 2).neg using 1
    simp [badg]
  rw [h.deriv]
  have hh := Real.exp_pos (badg x)
  nlinarith [sq_nonneg x]

theorem counterexample :
    sig badg 2 + sig badg (-2) < sig badg (2 + (-2)) := by
  have h : (3:ℝ) < Real.exp 4 := by
    linarith [Real.add_one_le_exp (4:ℝ)]
  have he : Real.exp (-4:ℝ) < 1/3 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply (div_lt_div_iff₀ (Real.exp_pos _) (by norm_num : (0:ℝ) < 3)).2
    linarith
  have hp := Real.exp_pos (-4:ℝ)
  norm_num [sig, badg]
  change Real.exp (-4:ℝ) / (1 + Real.exp (-4:ℝ)) +
    Real.exp (-4:ℝ) / (1 + Real.exp (-4:ℝ)) < (1:ℝ)/2
  rw [← add_div]
  apply (div_lt_iff₀ (by positivity : 0 < 1 + Real.exp (-4:ℝ))).2
  linarith

private theorem ratio_deriv (g : ℝ → ℝ) (hg : Differentiable ℝ g) (x : ℝ)
    (hx : x ≠ 0) :
    HasDerivAt (fun t => sig g t / t)
      (-(Real.exp (g x)) * (Real.exp (g x) + 1 - x * deriv g x) /
        (x^2 * (1 + Real.exp (g x))^2)) x := by
  have D := (Real.hasDerivAt_exp (g x)).comp x (hg x).hasDerivAt
  have hn : 1 + Real.exp (g x) ≠ 0 := by positivity
  have H := (D.div (D.const_add 1) hn).div (hasDerivAt_id x) hx
  convert H using 1
  simp
  field_simp [hx, hn]
  ring

theorem corrected_nonnegative (g : ℝ → ℝ) (hg : Differentiable ℝ g)
    (hc : ∀ t > 0, 0 ≤ Real.exp (g t) + 1 - t * deriv g t)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    sig g (x+y) ≤ sig g x + sig g y := by
  have hp : ∀ t, 0 < sig g t := by intro t; unfold sig; positivity
  rcases hx.eq_or_lt with h | hx
  · subst x; simp only [zero_add]; linarith [hp 0]
  rcases hy.eq_or_lt with h | hy
  · subst y; simp only [add_zero]; linarith [hp 0]
  have ha : AntitoneOn (fun t => sig g t / t) (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · intro t ht
      exact (ratio_deriv g hg t (ne_of_gt ht)).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : 0 < t := interior_subset ht
      exact (ratio_deriv g hg t (ne_of_gt ht')).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 < t := interior_subset ht
      rw [(ratio_deriv g hg t (ne_of_gt ht')).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le) (hc t ht'))
        (by positivity)
  have hxy : 0 < x+y := add_pos hx hy
  have h1 : sig g (x+y) / (x+y) * x ≤ sig g x :=
    (le_div_iff₀ hx).mp (ha hx hxy (by linarith))
  have h2 : sig g (x+y) / (x+y) * y ≤ sig g y :=
    (le_div_iff₀ hy).mp (ha hy hxy (by linarith))
  calc
    sig g (x+y) = sig g (x+y) / (x+y) * x +
        sig g (x+y) / (x+y) * y := by field_simp [ne_of_gt hxy]; ring
    _ ≤ sig g x + sig g y := add_le_add h1 h2

theorem corrected_nonpositive (g : ℝ → ℝ) (hg : Differentiable ℝ g)
    (hc : ∀ t < 0, 0 ≤ Real.exp (g t) + 1 - t * deriv g t)
    (x y : ℝ) (hx : x ≤ 0) (hy : y ≤ 0) :
    sig g (x+y) ≤ sig g x + sig g y := by
  have hp : ∀ t, 0 < sig g t := by intro t; unfold sig; positivity
  rcases hx.eq_or_lt with h | hx
  · subst x; simp only [zero_add]; linarith [hp 0]
  rcases hy.eq_or_lt with h | hy
  · subst y; simp only [add_zero]; linarith [hp 0]
  have ha : AntitoneOn (fun t => sig g t / t) (Iio 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iio _)
    · intro t ht
      exact (ratio_deriv g hg t (ne_of_lt ht)).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : t ∈ Iio (0:ℝ) := interior_subset ht
      exact (ratio_deriv g hg t (ne_of_lt ht')).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Iio (0:ℝ) := interior_subset ht
      rw [(ratio_deriv g hg t (ne_of_lt ht')).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le) (hc t ht'))
        (by positivity)
  have hxy : x+y < 0 := add_neg hx hy
  have h1 : sig g (x+y) / (x+y) * x ≤ sig g x :=
    (div_le_iff_of_neg hx).mp (ha hxy hx (by linarith))
  have h2 : sig g (x+y) / (x+y) * y ≤ sig g y :=
    (div_le_iff_of_neg hy).mp (ha hxy hy (by linarith))
  calc
    sig g (x+y) = sig g (x+y) / (x+y) * x +
        sig g (x+y) / (x+y) * y := by field_simp [ne_of_lt hxy]; ring
    _ ≤ sig g x + sig g y := add_le_add h1 h2

#print axioms counterexample_condition
#print axioms counterexample
#print axioms corrected_nonnegative
#print axioms corrected_nonpositive
end
end LeanMathProofs.Corrections.C0011
