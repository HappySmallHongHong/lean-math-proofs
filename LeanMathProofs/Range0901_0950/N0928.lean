import Mathlib.Tactic
import Mathlib.Data.Nat.Digits
/-! CMS COMC 2017 C1, official solutions p.11.
https://cms.math.ca/wp-content/uploads/2024/06/comc2017-official-solutions-en.pdf#page=12
P(n) = sum of decimal digits plus number of digits. -/
namespace LeanMathProofs.Range0901_0950.N0928
def P (n : ℕ) : ℕ := (Nat.digits 10 n).sum + (Nat.digits 10 n).length
theorem rec (n : ℕ) (h : n≠0) : P n = n%10 + 1 + P (n/10) := by
  unfold P
  rw [Nat.digits_eq_cons_digits_div (by decide : 1<10) h]
  simp
  omega
theorem zero : P 0=0 := by simp [P]
theorem pos2 (n : ℕ) (hn : 0<n) : 2≤P n := by
  rw [rec n (by omega)]
  by_cases h : n<10
  · have hd : n/10=0 := by omega
    have hm : n%10=n := by omega
    rw [hd,hm,zero]; omega
  · have hd : n/10 ≠ 0 := by omega
    rw [rec _ hd]
    omega
theorem part_a : P 2017=14 := by
  norm_num [rec,zero]
theorem part_b (n : ℕ) (hn : 0<n) : P n=4 ↔ n=3 ∨ n=11 ∨ n=20 ∨ n=100 := by
  constructor
  · intro h
    rw [rec n (by omega)] at h
    by_cases h1 : n<10
    · have hd : n/10=0 := by omega
      rw [hd,zero] at h
      omega
    · have hdiv : 0<n/10 := by omega
      rw [rec _ (by omega)] at h
      by_cases h2 : n<100
      · have hd : n/10/10=0 := by omega
        rw [hd,zero] at h
        omega
      · rw [rec _ (by omega)] at h
        by_cases h3 : n<1000
        · have hd : n/10/10/10=0 := by omega
          rw [hd,zero] at h
          omega
        · have hp := pos2 (n/10/10/10) (by omega)
          omega
  · rintro (rfl|rfl|rfl|rfl) <;> norm_num [rec,zero]
theorem part_c : ∃ n : ℕ, 0<n ∧ P (n+1)+50<P n := ⟨999999,by norm_num [rec,zero]⟩
#print axioms part_a
#print axioms part_b
#print axioms part_c
end LeanMathProofs.Range0901_0950.N0928
