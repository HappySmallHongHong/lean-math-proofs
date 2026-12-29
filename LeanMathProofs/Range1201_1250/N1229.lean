import Mathlib.Tactic
namespace LeanMathProofs.Range1201_1250.N1229
/-! CMS COMC 1997 A6. The touching distances from A on AD are equal.
For triangle ABD the distance is (AB+AD-BD)/2, and similarly for ACD. -/
theorem contact_length (bd dc ad e : ℝ)
    (base : bd+dc=200)
    (touchB : 2*e=137+ad-bd)
    (touchC : 2*e=241+ad-dc) :
    dc=152 ∧ bd=48 := by
  constructor <;> linarith
#print axioms contact_length
end LeanMathProofs.Range1201_1250.N1229
