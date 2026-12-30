import Mathlib

/- RaoSpacingSharpCircle — CRAN circular RaoSpacingTestDeg lines45–56 (n≥4; degrees modulo360)
Four circular ordered positions induce nonnegative gaps summing 360. Rao half-L1 deviation formula, zero and sharp upper characterization, cyclic invariance.
https://raw.githubusercontent.com/cran/circular/master/R/rao.spacing.test.R -/
namespace LeanMathProofs.Range1901_1950.N1937
noncomputable def U (a b c d : ℝ) := (|a-90|+|b-90|+|c-90|+|d-90|)/2
theorem gapModel (a b c d : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ b) (h2 : b ≤ c)
    (h3 : c ≤ d) (h4 : d < 360) :
    0 ≤ b-a ∧ 0 ≤ c-b ∧ 0 ≤ d-c ∧ 0 ≤ a-d+360 ∧
    (b-a)+(c-b)+(d-c)+(a-d+360)=360 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith
theorem bounds (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a+b+c+d=360) : 0 ≤ U a b c d ∧ U a b c d ≤ 270 := by
  unfold U
  constructor
  · positivity
  · rcases le_total 90 a with h|h
    all_goals rcases le_total 90 b with i|i
    all_goals rcases le_total 90 c with j|j
    all_goals rcases le_total 90 d with k|k
    all_goals rw [show |a-90| = _ by first | exact abs_of_nonneg (sub_nonneg.mpr h) | exact abs_of_nonpos (sub_nonpos.mpr h),
                  show |b-90| = _ by first | exact abs_of_nonneg (sub_nonneg.mpr i) | exact abs_of_nonpos (sub_nonpos.mpr i),
                  show |c-90| = _ by first | exact abs_of_nonneg (sub_nonneg.mpr j) | exact abs_of_nonpos (sub_nonpos.mpr j),
                  show |d-90| = _ by first | exact abs_of_nonneg (sub_nonneg.mpr k) | exact abs_of_nonpos (sub_nonpos.mpr k)]
    all_goals linarith
theorem zero_iff (a b c d : ℝ) : U a b c d=0 ↔ a=90 ∧ b=90 ∧ c=90 ∧ d=90 := by
  unfold U
  constructor
  · intro h
    have ha := abs_nonneg (a-90)
    have hb := abs_nonneg (b-90)
    have hc := abs_nonneg (c-90)
    have hd := abs_nonneg (d-90)
    have ea : |a-90|=0 := by linarith
    have eb : |b-90|=0 := by linarith
    have ec : |c-90|=0 := by linarith
    have ed : |d-90|=0 := by linarith
    exact ⟨sub_eq_zero.mp (abs_eq_zero.mp ea),sub_eq_zero.mp (abs_eq_zero.mp eb),sub_eq_zero.mp (abs_eq_zero.mp ec),sub_eq_zero.mp (abs_eq_zero.mp ed)⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num
theorem sharp_and_rotation (a b c d : ℝ) : U 90 90 90 90=0 ∧ U 0 0 0 360=270 ∧ U a b c d=U b c d a := by
  unfold U
  norm_num
  ring
theorem min_formula (a b c d : ℝ) (hs : a+b+c+d=360) :
    U a b c d=360-(min a 90+min b 90+min c 90+min d 90) := by
  have helper (x : ℝ) : |x-90|=x+90-2*min x 90 := by
    rcases le_total x 90 with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  unfold U
  rw [helper,helper,helper,helper]
  linarith
theorem upper_iff (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a+b+c+d=360) :
    U a b c d=270 ↔ (a=360 ∧ b=0 ∧ c=0 ∧ d=0) ∨ (a=0 ∧ b=360 ∧ c=0 ∧ d=0) ∨
      (a=0 ∧ b=0 ∧ c=360 ∧ d=0) ∨ (a=0 ∧ b=0 ∧ c=0 ∧ d=360) := by
  rw [min_formula a b c d hs]
  constructor
  · intro h
    rcases le_total a 90 with h1|h1
    all_goals rcases le_total b 90 with h2|h2
    all_goals rcases le_total c 90 with h3|h3
    all_goals rcases le_total d 90 with h4|h4
    all_goals rw [show min a 90 = _ by first | exact min_eq_left h1 | exact min_eq_right h1,
      show min b 90 = _ by first | exact min_eq_left h2 | exact min_eq_right h2,
      show min c 90 = _ by first | exact min_eq_left h3 | exact min_eq_right h3,
      show min d 90 = _ by first | exact min_eq_left h4 | exact min_eq_right h4] at h
    all_goals first | exfalso; linarith | exact Or.inl ⟨by linarith,by linarith,by linarith,by linarith⟩ |
      exact Or.inr (Or.inl ⟨by linarith,by linarith,by linarith,by linarith⟩) |
      exact Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith,by linarith,by linarith⟩)) |
      exact Or.inr (Or.inr (Or.inr ⟨by linarith,by linarith,by linarith,by linarith⟩))
  · rintro (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩) <;> norm_num
#print axioms min_formula
#print axioms upper_iff
#print axioms gapModel
#print axioms bounds
#print axioms zero_iff
#print axioms sharp_and_rotation
end LeanMathProofs.Range1901_1950.N1937
