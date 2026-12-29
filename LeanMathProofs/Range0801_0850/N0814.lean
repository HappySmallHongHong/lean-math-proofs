import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
/-! COMC 2017 B2, CMS official p.6. https://cms.math.ca/wp-content/uploads/2024/06/comc2017-official-solutions-en.pdf#page=6
Same-sex pairs of 20 people total 106, find product of group sizes. -/
namespace LeanMathProofs.Range0801_0850.N0814
theorem answer (a b : ℕ) (hs : a+b=20) (hp : a.choose 2+b.choose 2=106) : a*b=84 := by
  have ha : a≤20 := by omega
  have he : b=20-a := by omega
  subst b
  interval_cases a <;> norm_num [Nat.choose_two_right] at *
theorem attained : (6:ℕ)+14=20 ∧ Nat.choose 6 2+Nat.choose 14 2=106 ∧ (6:ℕ)*14=84 := by decide
#print axioms answer
#print axioms attained
end LeanMathProofs.Range0801_0850.N0814
