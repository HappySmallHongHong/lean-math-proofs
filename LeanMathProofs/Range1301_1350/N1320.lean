import Mathlib.Tactic

namespace LeanMathProofs.Range1301_1350.N1320
/-! UKMT Hamilton2024 question 3. Nonnegative counts a,b,c of group sizes 2,5,11. Group mean 4, person-weighted mean number of other members 6.
Primary source: https://ukmt.org.uk/wp-content/uploads/2024/03/Hamilton-Mathematical-Olympiad-2024-Question-Paper-1.pdf#page=3 -/
theorem classify (a b c : ℕ) :
    (2*a+5*b+11*c=4*(a+b+c) ∧ 2*a+20*b+110*c=6*(2*a+5*b+11*c)) ↔
    (∃ k : ℕ, a=19*k ∧ b=3*k ∧ c=5*k) := by
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨c/5, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨k,rfl,rfl,rfl⟩; omega
theorem groups (a b c : ℕ) (h1 : 2*a+5*b+11*c=4*(a+b+c))
    (h2 : 2*a+20*b+110*c=6*(2*a+5*b+11*c)) :
    27 ∣ a+b+c := by
  obtain ⟨k,rfl,rfl,rfl⟩ := (classify a b c).mp ⟨h1,h2⟩
  exact ⟨k,by omega⟩
#print axioms classify
#print axioms groups
end LeanMathProofs.Range1301_1350.N1320
