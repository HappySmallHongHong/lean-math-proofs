import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace LeanMathProofs.Range0001_0050.N0020

/-- A common divisor of two integers divides their sum and product. -/
private theorem gcd_dvd_sum_product (a b : ℕ) :
    Nat.gcd a b ∣ Nat.gcd (a+b) (a*b) := by
  exact Nat.dvd_gcd
    (Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) b)

/-- Swiss MO second round 2025, N1: the quotient is a positive integer,
    and its set of values is precisely the positive integers.
    Multiplicative equalities (with positive denominator) express EXACT division,
    rather than integer division which could silently truncate.
    Source: https://mathematical.olympiad.ch/fileadmin/user_upload/Archiv/Intranet/Olympiads/Mathematics/deploy/exams/2025/SecondRound/Exam/englishSecondRound2025.pdf -/
theorem swiss_mo_2025_n1 :
    (∀ a b : ℕ, 0<a → 0<b →
      ∃ k : ℕ, 0<k ∧ Nat.gcd (a+b) (a*b) = Nat.gcd a b*k) ∧
    (∀ k : ℕ, 0<k →
      ∃ a b : ℕ, 0<a ∧ 0<b ∧ Nat.gcd (a+b) (a*b) = Nat.gcd a b*k) := by
  constructor
  · intro a b ha hb
    rcases gcd_dvd_sum_product a b with ⟨k,hk⟩
    have hpos : 0 < Nat.gcd (a+b) (a*b) :=
      Nat.gcd_pos_of_pos_left _ (by omega)
    refine ⟨k, ?_, hk⟩
    by_contra! hz
    have hz' : k=0 := by omega
    simp [hz'] at hk
    omega
  · intro k hk
    by_cases h1 : k=1
    · subst k
      exact ⟨1,1,by decide,by decide,by decide⟩
    · have h2 : 2 ≤ k := by omega
      let d := k-1
      have hd : 0 < d := by dsimp [d]; omega
      have hs : k+k*d = k*k := by
        have hv : d+1=k := by dsimp [d]; omega
        calc
          k+k*d = k*(d+1) := by ring
          _ = k*k := by rw [hv]
      have hp : k*(k*d) = (k*k)*d := by ring
      have g1 : Nat.gcd k (k*d) = k := by
        apply Nat.dvd_antisymm (Nat.gcd_dvd_left _ _)
        exact Nat.dvd_gcd (dvd_refl _) ⟨d, rfl⟩
      have g2 : Nat.gcd (k*k) ((k*k)*d) = k*k := by
        apply Nat.dvd_antisymm (Nat.gcd_dvd_left _ _)
        exact Nat.dvd_gcd (dvd_refl _) ⟨d, rfl⟩
      refine ⟨k,k*d,hk,Nat.mul_pos hk hd,?_⟩
      rw [hs,hp,g2,g1]

#print axioms swiss_mo_2025_n1
end LeanMathProofs.Range0001_0050.N0020
