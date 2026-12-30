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
/-! Official HMMT 2026-feb-gutsQ13. Original mathematical formalization.
Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/guts/problems.pdf#page=4
Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/guts/solutions.pdf#page=8 -/
namespace LeanMathProofs.Range1801_1850.N1842
open BigOperators
def digits : Finset ℕ := Finset.range 10
def step (r d:ℕ) : ℕ := (r+d)%3
theorem append_mod (n d:ℕ) : (10*n+d)%3=step (n%3) d := by unfold step; omega
theorem concat (a b k:ℕ) : (a*10^k+b)%3=(a+b)%3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,←Nat.mul_assoc]
    have hh:(a*10^k*10+b)%3=(a*10^k+b)%3:=by omega
    exact hh.trans ih
def next (r:ℕ) : Finset ℕ := digits.filter fun d=>step r d≠0
def last (r:ℕ) : Finset ℕ := digits.filter fun d=>step r d=0
theorem next_card (r:ℕ) (h:r=1∨r=2) : (next r).card=7 := by rcases h with h|h <;> subst r <;> decide
theorem last_card (r:ℕ) (h:r=1∨r=2) : (last r).card=3 := by rcases h with h|h <;> subst r <;> decide
theorem next_state (r d:ℕ) (hd:d∈next r) : step r d=1∨step r d=2 := by
  have h:= (Finset.mem_filter.mp hd).2
  unfold step at *
  omega
def ways : ℕ→ℕ→ℕ
| 0,r=>(last r).card
| k+1,r=>∑ d∈next r,ways k (step r d)
theorem ways_formula (k r:ℕ) (hr:r=1∨r=2) : ways k r=3*7^k := by
  induction k generalizing r with
  | zero => simp [ways,last_card r hr]
  | succ k ih =>
    rw [ways]
    calc
      _ = ∑ d∈next r, (3*7^k) := Finset.sum_congr rfl (fun d hd=>ih _ (next_state r d hd))
      _ = _ := by rw [Finset.sum_const,smul_eq_mul,next_card r hr,pow_succ]; ring
def first : Finset ℕ := (Finset.range 10).filter fun d=>0<d∧d%3≠0
theorem first_card : first.card=6 := by decide
theorem answer : (∑ d∈first,ways 2024 (d%3))=18*7^2024 := by
  calc
    _ = ∑ d∈first,(3*7^2024) := Finset.sum_congr rfl (fun d hd=>ways_formula _ _ (by have hh: d%3≠0:=(Finset.mem_filter.mp hd).2.2; omega))
    _ = _ := by rw [Finset.sum_const,smul_eq_mul,first_card]; ring
#print axioms append_mod
#print axioms concat
#print axioms next_card
#print axioms last_card
#print axioms next_state
#print axioms ways_formula
#print axioms first_card
#print axioms answer
end LeanMathProofs.Range1801_1850.N1842
