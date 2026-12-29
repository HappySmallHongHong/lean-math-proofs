import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
namespace LeanMathProofs.Range0101_0150.N0122
def admissible (x y z : ℝ) : Prop := 0≤x ∧ 0≤y ∧ 0≤z ∧ 4*x+3*y+z=1
noncomputable def value (x y z : ℝ) := x+Real.sqrt (x^2+y^2+z^2)
theorem mr2026_j730 :
    (∀ x y z : ℝ, admissible x y z → 4/13 ≤ value x y z ∧ value x y z ≤ 1) ∧
    (∃ x y z : ℝ, admissible x y z ∧ value x y z=4/13) ∧
    (∃ x y z : ℝ, admissible x y z ∧ value x y z=1) := by
  refine ⟨?_,?_,?_⟩
  · intro x y z h
    rcases h with ⟨hx,hy,hz,h⟩
    let r := Real.sqrt (x^2+y^2+z^2)
    have hr : 0≤r := Real.sqrt_nonneg _
    have hsq : r^2=x^2+y^2+z^2 := Real.sq_sqrt (by positivity)
    have hbound : (3*x+12*y+4*z)^2≤169*r^2 := by
      nlinarith [sq_nonneg (12*x-3*y),sq_nonneg (4*x-3*z),sq_nonneg (4*y-12*z)]
    have hle : 3*x+12*y+4*z≤13*r := by
      by_contra! hh
      have hm := mul_pos (show 0<3*x+12*y+4*z-13*r by linarith)
        (show 0<3*x+12*y+4*z+13*r by linarith)
      nlinarith
    have hu : r≤x+y+z := by
      by_contra! hh
      have hm := mul_pos (show 0<r-(x+y+z) by linarith)
        (show 0<r+(x+y+z) by linarith)
      nlinarith [mul_nonneg hx hy,mul_nonneg hx hz,mul_nonneg hy hz]
    change 4/13≤x+r ∧ x+r≤1
    constructor <;> linarith
  · refine ⟨3/52,3/13,1/13,?_,?_⟩
    · norm_num [admissible]
    · unfold value
      have he : (3/52 : ℝ)^2+(3/13)^2+(1/13)^2=(1/4)^2 := by norm_num
      rw [he, Real.sqrt_sq (by norm_num : 0≤(1/4:ℝ))]
      norm_num
  · refine ⟨0,0,1,?_,?_⟩
    · norm_num [admissible]
    · norm_num [value]
#print axioms mr2026_j730
end LeanMathProofs.Range0101_0150.N0122
