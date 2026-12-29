import Mathlib.Tactic
/-! Andy Liu, Heaven and Earth, Mathematics Competitions 25(2) (2012), Earthly P18. -/
namespace LeanMathProofs.Range0901_0950.N0950
def Fits (c m s : ℕ) : Prop :=
  c ∈ ({15,16,18,19,20,31} : Finset ℕ) ∧ c+m+s=119 ∧ m=2*s
theorem unique_cottage (c m s : ℕ) (h : Fits c m s) : c=20 := by
  unfold Fits at h
  obtain ⟨hc,ht,hm⟩ := h
  simp only [Finset.mem_insert,Finset.mem_singleton] at hc
  rcases hc with h|h|h|h|h|h <;> omega
theorem witness : Fits 20 (16+19+31) (15+18) := by unfold Fits; decide
#print axioms unique_cottage
#print axioms witness
end LeanMathProofs.Range0901_0950.N0950
