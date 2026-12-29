import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace LeanMathProofs.Range0551_0600.N0587
open scoped BigOperators

def mountain (n : ℕ) : ℕ := (∑ i ∈ Finset.range n, (i+1)) + ∑ i ∈ Finset.range n, i

theorem mountain_eq_square (n : ℕ) : mountain n=n^2 := by
  induction n with
  | zero => simp [mountain]
  | succ n ih =>
    unfold mountain at *
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    nlinarith

theorem prime_divisors (p : ℕ) (hp : p.Prime) :
    p∣mountain 2019 ↔ p=3 ∨ p=673 := by
  rw [mountain_eq_square,show (2019:ℕ)^2=(3*673)*(3*673) by decide]
  constructor
  · intro h
    have hd : p∣3*673 := (hp.dvd_mul.mp h).elim id id
    rcases hp.dvd_mul.mp hd with h3|h673
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h3)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 673)).mp h673)
  · rintro (rfl|rfl)
    · exact ⟨673*(3*673),by ring⟩
    · exact ⟨3*(3*673),by ring⟩

#print axioms mountain_eq_square
#print axioms prime_divisors
end LeanMathProofs.Range0551_0600.N0587
