import Mathlib.Tactic.IntervalCases
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2022/2022FermatContest.html
Q14. At most three shirts per colour, three colours. A drawn set
contains three equal colours iff a count is ≥3 and three unequal
colours iff all three counts positive. Smallest guaranteed draw count. -/
namespace LeanMathProofs.Range0501_0550.N0535
def good (r b g : ℕ) : Prop := 3≤r ∨ 3≤b ∨ 3≤g ∨ (0<r ∧ 0<b ∧ 0<g)
theorem guarantee (r b g : ℕ) (_hr : r≤3) (_hb : b≤3) (_hg : g≤3)
    (h : 5≤r+b+g) : good r b g := by
  unfold good
  omega
theorem smaller_failure (n : ℕ) (hn : n<5) :
    ∃ r b g, r≤3 ∧ b≤3 ∧ g≤3 ∧ r+b+g=n ∧ ¬good r b g := by
  refine ⟨min n 2,n-min n 2,0,?_⟩
  unfold good
  omega
#print axioms guarantee
#print axioms smaller_failure
end LeanMathProofs.Range0501_0550.N0535
