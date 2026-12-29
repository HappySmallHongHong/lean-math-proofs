import Mathlib.Tactic
namespace LeanMathProofs.Range1201_1250.N1226
/-! CMS COMC 1996 A8. Integer solutions of 6x²−3xy−13x+5y=−11.
The equivalent factored equation is (3x−5)(y−2x+1)=6. -/
theorem classify (x y : ℤ) :
    6*x^2-3*x*y-13*x+5*y= -11 ↔ (x=1 ∧ y= -2) ∨ (x=2 ∧ y=9) := by
  constructor
  · intro he
    have h : (3*x-5)*(y-2*x+1)=6 := by nlinarith only [he]
    have hn : y-2*x+1≠0 := by intro hh; rw [hh,mul_zero] at h; omega
    have hbound : |3*x-5|≤6 := by
      have habs : |3*x-5| * |y-2*x+1|=6 := by rw [← abs_mul,h]; norm_num
      have h1 : (1:ℤ)≤|y-2*x+1| := by
        have hp : 0 < |y-2*x+1| := abs_pos.mpr hn
        omega
      nlinarith [mul_nonneg (abs_nonneg (3*x-5)) (sub_nonneg.mpr h1)]
    have lo : -6≤3*x-5 := (abs_le.mp hbound).1
    have hi : 3*x-5≤6 := (abs_le.mp hbound).2
    have hx0 : 0≤x := by omega
    have hx3 : x≤3 := by omega
    interval_cases x <;> norm_num at h ⊢ <;> omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num
#print axioms classify
end LeanMathProofs.Range1201_1250.N1226
