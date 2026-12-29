import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2026FermatContest.html
Q22. 20 by 26 rectangle, n full-height strips width2 and n full-width
strips height2; within each orientation disjoint. Area counted by
inclusion-exclusion: each of n² crossings has area4, so painted
area is 92n-4n² and unpainted area (20-2n)(26-2n). Non-overlap
forces 2n≤20 and 2n≤26. Fraction painted 12/13 gives area480. -/
namespace LeanMathProofs.Range0501_0550.N0543
def config (n : ℤ) : Prop :=
  0≤n ∧ 2*n≤20 ∧ 2*n≤26 ∧ 13*(92*n-4*n^2)=12*20*26
theorem count_iff (n : ℤ) : config n ↔ n=8 := by
  constructor
  · rintro ⟨hn,h1,h2,he⟩
    have hz : (n-8)*(n-15)=0 := by nlinarith
    rcases mul_eq_zero.mp hz with hz|hz <;> omega
  · rintro rfl
    unfold config
    decide
#print axioms count_iff
end LeanMathProofs.Range0501_0550.N0543
