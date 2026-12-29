import Mathlib

namespace LeanMathProofs.Range1551_1600.N1584

/-- Decimal digit sum for numbers less than one billion, including leading zeroes. -/
def digitSum (n : ℕ) :=
  n%10 + n/10%10 + n/100%10 + n/1000%10 + n/10000%10+
  n/100000%10+n/1000000%10+n/10000000%10+n/100000000%10

theorem upper (N : ℕ) (h1 : 1000000 ≤ N) (h2 : N ≤ 10000000) :
    digitSum (25*N) ≤ 67 := by
  let n := 25*N
  change digitSum n ≤ 67
  have hn : n ≤ 250000000 := by dsimp [n]; omega
  have h25 : n % 25 = 0 := by dsimp [n]; omega
  have hl : n % 100 = 0 ∨ n % 100 = 25 ∨ n % 100 = 50 ∨ n % 100 = 75 := by omega
  have hlow : n%10+n/10%10 ≤ 12 := by omega
  have htop : n/100000000%10+n/10000000%10 ≤ 10 := by omega
  have hm : n/100%10<10 ∧ n/1000%10<10 ∧ n/10000%10<10 ∧
      n/100000%10<10 ∧ n/1000000%10<10 := by omega
  unfold digitSum
  omega

theorem attained : ∃ N : ℕ, 1000000 ≤ N ∧ N ≤ 10000000 ∧ digitSum (25*N)=67 := by
  exact ⟨7999999, by decide⟩

#print axioms upper
#print axioms attained

end LeanMathProofs.Range1551_1600.N1584
