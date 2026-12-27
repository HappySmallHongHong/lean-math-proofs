import Mathlib.Tactic
namespace Fryer2009Q4c
/-- rep k is the decimal integer with k repeated 2 digits. -/
def rep : ℕ → ℕ
| 0 => 0
| k+1 => 10*rep k+2
def total : ℕ := ((List.range 101).map (fun k => rep (k+1))).sum
theorem digit_count : 10^100≤total ∧ total<10^101 := by decide
theorem middle : total/10^50%10=3 := by decide
#print axioms digit_count
#print axioms middle
end Fryer2009Q4c
