import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/- Witkowski (2015), J. Math. Inequal. 9(4), Theorem 10.2, Eq. (23), p. 1090.
The printed numerator is absolute but the sine argument is signed.
The corrected mean uses the absolute argument (or the signed numerator). -/
namespace LeanMathProofs.Corrections.C0060

noncomputable def A (x y : ℝ) : ℝ := (x+y)/2
noncomputable def printed (x y : ℝ) : ℝ := |x-y|/(2*Real.sin ((x-y)/(x+y)))
noncomputable def corrected (x y : ℝ) : ℝ :=
  if x=y then x else |x-y|/(2*Real.sin (|x-y|/(x+y)))

theorem printed_counterexample : printed 1 2 < A 1 2 := by
  have hs : Real.sin (-(1/3 : ℝ)) < 0 := by
    apply Real.sin_neg_of_neg_of_neg_pi_lt <;> linarith [Real.two_le_pi]
  have hneg : printed 1 2 < 0 := by
    unfold printed
    apply div_neg_of_pos_of_neg
    · norm_num
    · convert mul_neg_of_pos_of_neg (by norm_num : (0:ℝ)<2) hs using 2; norm_num
  unfold A
  norm_num at *
  linarith

private theorem strong_sine_bound {z : ℝ} (hz : 0 ≤ z) :
    z-z^3/6 ≤ Real.sin z := by
  let f : ℝ → ℝ := fun t => Real.sin t - t + t^3/6
  have hd (t : ℝ) : HasDerivAt f (Real.cos t-1+t^2/2) t := by
    convert ((Real.hasDerivAt_sin t).sub (hasDerivAt_id t)).add
      (((hasDerivAt_id t).pow 3).div_const 6) using 1; simp [f]; ring
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)).continuousOn
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hd t).deriv]
      linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have h := hm (show (0:ℝ) ∈ Set.Ici 0 by simp) (show z ∈ Set.Ici 0 from hz) hz
  have hh : 0 ≤ Real.sin z-z+z^3/6 := by simpa [f] using h
  linarith

theorem corrected_bounds (x y : ℝ) (hx : 0<x) (hy : 0<y) :
    A x y ≤ corrected x y ∧
    corrected x y ≤ A x y * (6 * (A x y)^2 / (5*(A x y)^2+x*y)) := by
  have hs : 0<x+y := by positivity
  have ha : 0<A x y := by unfold A; positivity
  have hb : 0<5*(A x y)^2+x*y := by positivity
  by_cases he : x=y
  · subst y
    unfold corrected A
    rw [if_pos rfl]
    constructor
    · linarith
    · rw [show (x+x)/2 = x by ring]
      rw [show 5*x^2+x*x = 6*x^2 by ring, div_self (by positivity : 6*x^2 ≠ 0), mul_one]
  have hd : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr he)
  let z := |x-y|/(x+y)
  have hz : 0<z := div_pos hd hs
  have hzl : z<1 := by
    dsimp [z]
    apply (div_lt_iff₀ hs).mpr
    rw [abs_lt]
    constructor <;> linarith
  have hsin : 0<Real.sin z := Real.sin_pos_of_pos_of_lt_pi hz (by linarith [Real.two_le_pi])
  have hsine : Real.sin z ≤ z := Real.sin_le hz.le
  have ht : z-z^3/6 ≤ Real.sin z := strong_sine_bound hz.le
  have hz2 : z^2<1 := by nlinarith [mul_pos hz (sub_pos.mpr hzl)]
  have hden : 0<6-z^2 := by linarith
  have hm : corrected x y = A x y * (z/Real.sin z) := by
    unfold corrected A
    rw [if_neg he]
    dsimp [z]
    field_simp [hs.ne',hsin.ne']
    ring
  have heq : 6*(A x y)^2/(5*(A x y)^2+x*y) = 6/(6-z^2) := by
    apply (div_eq_div_iff hb.ne' hden.ne').mpr
    have hzz : z^2 = (x-y)^2/(x+y)^2 := by
      dsimp [z]
      rw [div_pow,sq_abs]
    rw [hzz]
    unfold A
    field_simp [hs.ne']
    ring
  have hzlow : 1≤z/Real.sin z := (le_div_iff₀ hsin).mpr (by nlinarith)
  have hzup : z/Real.sin z≤6/(6-z^2) := by
    apply (div_le_div_iff₀ hsin hden).mpr
    nlinarith [ht]
  rw [hm,heq]
  exact ⟨by simpa using mul_le_mul_of_nonneg_left hzlow ha.le,
    mul_le_mul_of_nonneg_left hzup ha.le⟩

theorem corrected_eq_signed (x y : ℝ) (hne : x ≠ y) :
    corrected x y = (x-y)/(2*Real.sin ((x-y)/(x+y))) := by
  unfold corrected
  rw [if_neg hne]
  rcases le_or_gt y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [abs_of_neg (sub_neg.mpr h), show -(x-y)/(x+y) = -((x-y)/(x+y)) by ring, Real.sin_neg, mul_neg, neg_div_neg_eq]

#print axioms printed_counterexample
#print axioms corrected_eq_signed
#print axioms corrected_bounds
end LeanMathProofs.Corrections.C0060
