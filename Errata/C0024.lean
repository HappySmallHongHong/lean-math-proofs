import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/- Goswami–Páles (2023), Proposition 3.4, p.468, DOI 10.7153/jmi-2023-17-31.
The one-sided slope hypothesis must be replaced by absolute slope in Eq.14.
The proof covers all x,y in the domain, including equality. -/
namespace LeanMathProofs.Corrections.C0024

noncomputable def I (x : ℝ) : Prop := 0 < x ∧ x < 1
noncomputable def error (t : ℝ) : ℝ := 1 + t
noncomputable def slope (u : ℝ) : ℝ := 1 / (1 - u)
noncomputable def transformed (Φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t = 0 then 0 else 2 * Φ t / t

theorem error_increasing : StrictMono error := by
  intro x y h
  unfold error
  linarith

theorem error_nonnegative (t : ℝ) (ht : 0 ≤ t) : 0 ≤ error t := by
  unfold error
  linarith

theorem zero_affine (x y t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    |(0 : ℝ)| ≤ t * error ((1-t)*|x-y|) + (1-t) * error (t*|x-y|) := by
  rw [abs_zero]
  exact add_nonneg (mul_nonneg ht (error_nonnegative _ (mul_nonneg (sub_nonneg.mpr ht1) (abs_nonneg _))))
    (mul_nonneg (sub_nonneg.mpr ht1) (error_nonnegative _ (mul_nonneg ht (abs_nonneg _))))

theorem one_sided_slope (x u : ℝ) (hx : I x) (hu : I u) :
    0 + (x-u) * slope u ≤ 0 + error |x-u| := by
  have hd : 0 < 1-u := sub_pos.mpr hu.2
  have h₁ : (x-u) / (1-u) ≤ 1 := (div_le_iff₀ hd).2 (by linarith [hx.2])
  have h₂ : 1 ≤ error |x-u| := by unfold error; linarith [abs_nonneg (x-u)]
  simp only [zero_add, slope, mul_one_div]
  exact h₁.trans h₂

theorem exact_counterexample :
    I (1/2) ∧ I (9/10) ∧
    |slope (1/2)-slope (9/10)| > transformed error |(1/2:ℝ)-(9/10)| := by
  norm_num [I, slope, transformed, error, abs_of_neg]

theorem corrected (D : Set ℝ) (Φ f φ : ℝ → ℝ)
    (h : ∀ x ∈ D, ∀ u ∈ D, |f u - f x - (u - x) * φ u| ≤ Φ |u - x|)
    (x y : ℝ) (hx : x ∈ D) (hy : y ∈ D) :
    |φ x - φ y| ≤ transformed Φ |x - y| := by
  by_cases he : x = y
  · subst y; simp [transformed]
  have hxy : |f x-f y-(x-y)*φ x| ≤ Φ |x-y| := h y hy x hx
  have hyx : |f y-f x-(y-x)*φ y| ≤ Φ |x-y| := by
    simpa only [abs_sub_comm y x] using h x hx y hy
  have hpos : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr he)
  rw [transformed, if_neg (ne_of_gt hpos), le_div_iff₀ hpos]
  have hsum : (f x-f y-(x-y)*φ x)+(f y-f x-(y-x)*φ y) =
    (y-x)*(φ x-φ y) := by ring
  calc
    |φ x-φ y| * |x-y| = |(y-x)*(φ x-φ y)| := by rw [abs_mul, abs_sub_comm y x, mul_comm]
    _ = |(f x-f y-(x-y)*φ x)+(f y-f x-(y-x)*φ y)| := by rw [hsum]
    _ ≤ |f x-f y-(x-y)*φ x| + |f y-f x-(y-x)*φ y| := abs_add_le _ _
    _ ≤ 2 * Φ |x-y| := by linarith

#print axioms error_increasing
#print axioms error_nonnegative
#print axioms zero_affine
#print axioms one_sided_slope
#print axioms exact_counterexample
#print axioms corrected
end LeanMathProofs.Corrections.C0024
