import Mathlib
namespace LeanMathProofs.Range1551_1600.N1576
theorem swingBalance (W L s : ℝ) (hW : 0<W) (hL : 0<L) :
    (1-W/(W+L))*(s/L) = s/(W+L) ∧ W/(W+L)*(s/W)=s/(W+L) := by
  have hs : 0<W+L := by positivity
  constructor
  · field_simp [hs.ne',hL.ne']; ring
  · field_simp [hs.ne',hW.ne']; ring
theorem initiativeVsPrevention (W L s : ℝ) (hW : 0<W) (hL : 0<L) (hs : 0<s) :
    s/L ≤ s/W ↔ W≤L := by
  rw [div_le_div_iff₀ hL hW]
  exact mul_le_mul_left hs
#print axioms swingBalance
#print axioms initiativeVsPrevention
end LeanMathProofs.Range1551_1600.N1576
