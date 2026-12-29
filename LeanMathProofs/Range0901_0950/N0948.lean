import Mathlib.Tactic
/-! Andy Liu, Heaven and Earth, Mathematics Competitions 25(2) (2012), Earthly P13. -/
namespace LeanMathProofs.Range0901_0950.N0948
def Fits (c i o m : ℕ) : Prop := c=i ∧ 4*m=c+i+o+m ∧ 10*c+8*i+5*o=99
theorem counts (c i o m : ℕ) : Fits c i o m ↔ c=3 ∧ i=3 ∧ o=9 ∧ m=5 := by
  unfold Fits
  omega
theorem shots (c i o m : ℕ) (h : Fits c i o m) : c+i+o+m=20 := by
  have q:=(counts c i o m).mp h
  omega
#print axioms counts
#print axioms shots
end LeanMathProofs.Range0901_0950.N0948
