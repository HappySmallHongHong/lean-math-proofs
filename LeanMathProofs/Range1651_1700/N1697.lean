import Mathlib
namespace LeanMathProofs.Range1651_1700.N1697
/- Moors (1988), octile-based kurtosis: ordered octiles and
positive interquartile spread are given, no sampling calibration. -/
noncomputable def moors (q1 q2 q3 q5 q6 q7 : ℝ) : ℝ :=
  (q7-q5+q3-q1)/(q6-q2)

theorem moors_nonnegative (q1 q2 q3 q5 q6 q7 : ℝ)
    (h13 : q1≤q3) (h57 : q5≤q7) (h26 : q2<q6) :
    0 ≤ moors q1 q2 q3 q5 q6 q7 := by
  unfold moors
  exact div_nonneg (by linarith) (by linarith)

theorem moors_zero (q1 q2 q3 q5 q6 q7 : ℝ)
    (h13 : q1≤q3) (h57 : q5≤q7) (h26 : q2<q6) :
    moors q1 q2 q3 q5 q6 q7=0 ↔ q1=q3 ∧ q5=q7 := by
  unfold moors
  rw [div_eq_zero_iff, or_iff_left (sub_ne_zero.mpr (ne_of_gt h26))]
  constructor
  · intro h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h,k⟩
    rw [h,k]
    ring

theorem moors_affine (q1 q2 q3 q5 q6 q7 a b : ℝ) (ha : a>0) (h26 : q2<q6) :
    moors (a*q1+b) (a*q2+b) (a*q3+b) (a*q5+b) (a*q6+b) (a*q7+b) =
      moors q1 q2 q3 q5 q6 q7 := by
  unfold moors
  have h : q6-q2 ≠ 0 := by linarith
  rw [show a*q7+b-(a*q5+b)+(a*q3+b)-(a*q1+b)=a*(q7-q5+q3-q1) by ring,
    show a*q6+b-(a*q2+b)=a*(q6-q2) by ring]
  field_simp [ne_of_gt ha,h]; ring

theorem moors_reflection (q1 q2 q3 q5 q6 q7 : ℝ) :
    moors (-q7) (-q6) (-q5) (-q3) (-q2) (-q1) =
      moors q1 q2 q3 q5 q6 q7 := by
  unfold moors
  congr 1 <;> ring

#print axioms moors_nonnegative
#print axioms moors_zero
#print axioms moors_affine
#print axioms moors_reflection
end LeanMathProofs.Range1651_1700.N1697
