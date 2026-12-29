import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.IntervalCases
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2020/2020FermatContest.html
Q18. Four teams give six games (one per unordered pair). A win/loss
contributes 3 league points, a draw contributes 2. A subset of the six
games records the draws: each subset can occur by choosing arbitrarily
a winner for every other game. Classify possible total S. -/
namespace LeanMathProofs.Range0551_0600.N0590
def score (draws : Finset (Fin 6)) : ℕ := 3*(6-draws.card)+2*draws.card
theorem bound (draws : Finset (Fin 6)) : 12≤score draws ∧ score draws≤18 := by
  have h := Finset.card_le_univ draws
  simp at h
  unfold score
  omega
theorem totals (S : ℕ) : (∃ draws,score draws=S) ↔ 12≤S ∧ S≤18 := by
  constructor
  · rintro ⟨d,rfl⟩
    exact bound d
  · rintro ⟨hl,hu⟩
    interval_cases S
    · exact ⟨{0,1,2,3,4,5},by decide⟩
    · exact ⟨{0,1,2,3,4},by decide⟩
    · exact ⟨{0,1,2,3},by decide⟩
    · exact ⟨{0,1,2},by decide⟩
    · exact ⟨{0,1},by decide⟩
    · exact ⟨{0},by decide⟩
    · exact ⟨∅,by decide⟩
#print axioms bound
#print axioms totals
end LeanMathProofs.Range0551_0600.N0590
