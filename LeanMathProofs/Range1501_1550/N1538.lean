import Mathlib
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace LeanMathProofs.Range1501_1550.N1538

/-- Doubled coordinates of the midpoint of (i,i+2) and (j,j+2). -/
def mid2 (i j : ℕ) : ℕ × ℕ := (i+j, i+j+4)
theorem sum_range (s : ℕ) : (∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ 20 ∧ i+j=s) ↔ 3 ≤ s ∧ s ≤ 39 := by
  constructor
  · rintro ⟨i,j,hi,hij,hj,rfl⟩; omega
  · intro h
    by_cases hs : s ≤ 21
    · exact ⟨1,s-1,by omega,by omega,by omega,by omega⟩
    · exact ⟨s-20,20,by omega,by omega,by omega,by omega⟩

def distinctMidpoints : Finset (ℕ × ℕ) :=
  (((Finset.Icc 1 20) ×ˢ (Finset.Icc 1 20)).filter (fun p : ℕ×ℕ => p.1<p.2)).image (fun p => mid2 p.1 p.2)
theorem midpoint_count : distinctMidpoints.card=37 := by decide
#print axioms sum_range
#print axioms midpoint_count

end LeanMathProofs.Range1501_1550.N1538
