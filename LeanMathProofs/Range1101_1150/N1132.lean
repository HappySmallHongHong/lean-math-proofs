import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! CEMC Hypatia 2003 Q3. Sphere radius5 centered at height5,
cone radius5 at floor and height10. Interior horizontal slices:
sphere radius²=25-(h-5)², cone radius=(10-h)/2.
The official solution also counts height10, where both slices collapse to points. -/
namespace LeanMathProofs.Range1101_1150.N1132

theorem equal_closed_slice (h : ℝ) :
    (0≤h ∧ h≤10 ∧ Real.pi*(25-(h-5)^2)=Real.pi*((10-h)/2)^2) ↔
      h=2 ∨ h=10 := by
  constructor
  · rintro ⟨_,_,he⟩
    have h' := mul_left_cancel₀ (ne_of_gt Real.pi_pos) he
    have hf : (h-2)*(h-10)=0 := by nlinarith
    rcases mul_eq_zero.mp hf with hz|hz
    · left; linarith
    · right; linarith
  · rintro (rfl|rfl) <;> norm_num

theorem equal_nonzero_slice (h : ℝ) :
    (0<h ∧ h<10 ∧ Real.pi*(25-(h-5)^2)=Real.pi*((10-h)/2)^2) ↔ h=2 := by
  constructor
  · rintro ⟨_,hh,he⟩
    have h' := mul_left_cancel₀ (ne_of_gt Real.pi_pos) he
    have hf : (h-2)*(h-10)=0 := by nlinarith
    rcases mul_eq_zero.mp hf with hz|hz <;> linarith
  · intro hh
    rw [hh]
    norm_num

#print axioms equal_closed_slice
#print axioms equal_nonzero_slice
end LeanMathProofs.Range1101_1150.N1132
