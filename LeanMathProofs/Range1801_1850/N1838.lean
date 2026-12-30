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
/-! Official HMMT 2026-feb-gutsQ6.
    Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/guts/problems.pdf#page=2
    Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/guts/solutions.pdf#page=4
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1801_1850.N1838
open BigOperators

def product : ℕ→ℕ | 0=>1 | k+1=>Nat.choose (2^(k+1)) (2^k)*(product k)^2
theorem telescoping (k:ℕ) : product k= Nat.factorial (2^k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [product,ih,pow_two,pow_succ, Nat.mul_comm (2^k) 2, two_mul, ← Nat.mul_assoc]
    exact Nat.add_choose_mul_factorial_mul_factorial _ _
theorem maximum (n:ℕ) (h:Nat.factorial n∣product 8) : n≤256 := by
  rw [telescoping] at h; change Nat.factorial n∣Nat.factorial 256 at h
  have hh:=Nat.le_of_dvd (Nat.factorial_pos 256) h
  by_contra! hlt
  have hlt' : Nat.factorial 256<Nat.factorial n := (Nat.factorial_lt (by decide : 0<256)).2 hlt
  omega
theorem witness : Nat.factorial 256∣product 8 := by rw [telescoping]; exact dvd_rfl
#print axioms telescoping
#print axioms maximum
#print axioms witness

end LeanMathProofs.Range1801_1850.N1838
