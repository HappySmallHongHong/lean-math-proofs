import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! CEMC 2012 Fryer Q3(d). Six consecutive positive integers occupy
each row, reversed on alternate rows; reversal does not change the sum. -/
namespace LeanMathProofs.Range1001_1050.N1007

def rowSum (r : ℕ) : ℤ :=
  (6 * (r : ℤ) - 5) + (6 * (r : ℤ) - 4) + (6 * (r : ℤ) - 3) +
  (6 * (r : ℤ) - 2) + (6 * (r : ℤ) - 1) + 6 * (r : ℤ)

theorem valid_rows (r : ℕ) :
    (0 < r ∧ 10000 < rowSum r ∧ rowSum r < 20000) ↔ 279 ≤ r ∧ r ≤ 555 := by
  unfold rowSum
  omega

theorem row_count :
    (Finset.Icc 279 555 : Finset ℕ).card = 277 := by norm_num [Nat.card_Icc]

#print axioms valid_rows
#print axioms row_count
end LeanMathProofs.Range1001_1050.N1007
