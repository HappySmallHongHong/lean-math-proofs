import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! Official HMMT 2025-nov-gutsQ8. Original mathematical formalization.
Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2025/nov/guts/problems.pdf#page=2
Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2025/nov/guts/solutions.pdf#page=4 -/
namespace LeanMathProofs.Range1801_1850.N1847
open BigOperators
theorem prime_class (p:ℕ) (hp:Nat.Prime p) : p∣20202525 ↔ p=3∨p=5∨p=7∨p=101∨p=127 := by
  rw [show (20202525:ℕ)=3*(3*(5*(5*(7*(101*127))))) by decide]
  simp only [hp.dvd_mul]
  have h3:Nat.Prime 3:=by decide
  have h5:Nat.Prime 5:=by decide
  have h7:Nat.Prime 7:=by decide
  have h101:Nat.Prime 101:=by decide
  have h127:Nat.Prime 127:=by decide
  simp only [Nat.dvd_prime h3,Nat.dvd_prime h5,Nat.dvd_prime h7,Nat.dvd_prime h101,Nat.dvd_prime h127,hp.ne_one,false_or]
  tauto
theorem exact_set : (20202525:ℕ).primeFactors = {3,5,7,101,127} := by
  ext p
  rw [Nat.mem_primeFactors]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨hp,hd,_⟩
    exact (prime_class p hp).mp hd
  · intro h
    have hp:Nat.Prime p:=by rcases h with h|h|h|h|h <;> subst p <;> decide
    exact ⟨hp,(prime_class p hp).mpr h,by decide⟩
theorem answer : (∑ p ∈ (20202525:ℕ).primeFactors,p)=243 := by rw [exact_set]; decide
#print axioms prime_class
#print axioms exact_set
#print axioms answer
end LeanMathProofs.Range1801_1850.N1847
