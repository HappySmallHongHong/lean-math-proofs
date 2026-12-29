import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-!
# CSMC 2025 B2(b)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2025CSMC.html
Normalize Q=(0,0), P=(0,4), T=(3,0), R=(3+t,0) with t=TR>0.
The vectors PT=(3,-4) and PR=(3+t,-4) enclose angle 45°, so their
positive determinant equals their dot product. No division by a length
is necessary; their nondegenerate lengths follow from PQ=4.
-/
namespace LeanMathProofs.Range0251_0300.N0283
def Config (t : ℝ) : Prop := 0<t ∧ 3*(3+t)+16=4*t
theorem length_iff (t : ℝ) : Config t ↔ t=25 := by
  constructor
  · rintro ⟨_,h⟩; linarith
  · rintro rfl; norm_num [Config]
#print axioms length_iff
end LeanMathProofs.Range0251_0300.N0283
