import Mathlib.Tactic
namespace LeanMathProofs.Range1351_1400.N1367
-- INTEGERS 26 (2026), A122, Lemma 2, gcd invariance arbitrary recurrence.
private theorem gcdadd (a b : ℤ) : Int.gcd (a+b) b=Int.gcd a b := by
  apply Nat.dvd_antisymm
  · have h1 : ((Int.gcd (a+b) b : ℕ):ℤ) ∣ a+b := Int.gcd_dvd_left
    have h2 : ((Int.gcd (a+b) b : ℕ):ℤ) ∣ b := Int.gcd_dvd_right
    have h3 : ((Int.gcd (a+b) b : ℕ):ℤ) ∣ a := by simpa using dvd_sub h1 h2
    exact_mod_cast (Int.dvd_coe_gcd h3 h2)
  · have h1 : ((Int.gcd a b : ℕ):ℤ) ∣ a := Int.gcd_dvd_left
    have h2 : ((Int.gcd a b : ℕ):ℤ) ∣ b := Int.gcd_dvd_right
    exact_mod_cast (Int.dvd_coe_gcd (dvd_add h1 h2) h2)
theorem solution (P : ℕ→ℤ) (h : ∀ n,P (n+2)=P (n+1)+P n) (n : ℕ) :
    Int.gcd (P (n+1)) (P n) = Int.gcd (P 1) (P 0) ∧
    Int.gcd (P (n+2)) (P n) = Int.gcd (P 1) (P 0) := by
  have rec : ∀ k, Int.gcd (P (k+1)) (P k) = Int.gcd (P 1) (P 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change Int.gcd (P (k+2)) (P (k+1))=_
      rw [h k,add_comm,gcdadd,Int.gcd_comm]
      exact ih
  refine ⟨rec n,?_⟩
  rw [h n,gcdadd]
  exact rec n
#print axioms solution
end LeanMathProofs.Range1351_1400.N1367
