import Mathlib.Data.Nat.Digits
import Mathlib.Tactic
/-! Andy Liu, Heaven and Earth, Mathematics Competitions 25(2) (2012),
Heavenly P22 p15, https://www.wfnmc.org/Journal%202012%202.pdf#page=19 .
Least digit sum of positive multiples 777 is 3, first such 10101. -/
namespace LeanMathProofs.Range1001_1050.N1016
def digitSum (n:ℕ) := (Nat.digits 10 n).sum

theorem sum_positive (n:ℕ) (hn:0<n) : 0<digitSum n := by
  have aux (l : List ℕ) (h:l.sum=0) : Nat.ofDigits 10 l=0 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.sum_cons] at h
      have h1:a=0 := by omega
      have h2:l.sum=0 := by omega
      simp [Nat.ofDigits,h1,ih h2]
  by_contra! h
  have hh := aux (Nat.digits 10 n) (by unfold digitSum at h; omega)
  rw [Nat.ofDigits_digits] at hh
  omega

theorem lower (n:ℕ) (hn:0<n) (hd:777∣n) : 3≤digitSum n := by
  have h3 : 3∣digitSum n := (Nat.three_dvd_iff n).mp ((by decide : 3∣777).trans hd)
  exact Nat.le_of_dvd (sum_positive n hn) h3

theorem exact_first : 777 ∣ (10101:ℕ) ∧ digitSum 10101=3 := by
  constructor
  · decide
  · norm_num [digitSum]

theorem first_min (n : ℕ) (hn:0<n) (hd:777∣n) (hs:digitSum n=3) : 10101≤n := by
  obtain ⟨k,rfl⟩:=hd
  by_contra! h
  have hk : 0<k := by omega
  have hk2 : k<13 := by omega
  interval_cases k <;> norm_num [digitSum] at hs

#print axioms sum_positive
#print axioms lower
#print axioms exact_first
#print axioms first_min
end LeanMathProofs.Range1001_1050.N1016
