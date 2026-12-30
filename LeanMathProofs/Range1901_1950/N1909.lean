import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Digits
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Defs

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! Official HMMT 2026-nov-gutsQ22. Original mathematical formalization.
Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/guts/problems.pdf#page=4
Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/guts/solutions.pdf#page=15 -/
namespace LeanMathProofs.Range1901_1950.N1909
open BigOperators

def sumDigits : ℕ→ℕ→ℕ
| 0,_=>0
| k+1,n=>n%10+sumDigits k (n/10)
theorem digits_correct (k n:ℕ) (hn:n<10^k) : sumDigits k n=(Nat.digits 10 n).sum := by
  induction k generalizing n with
  | zero =>
    have h:n=0:=by simpa using hn
    subst n; simp [sumDigits,Nat.digits_zero]
  | succ k ih =>
    by_cases hz:n=0
    · subst n
      have h:=ih 0 (by positivity)
      simp [sumDigits,Nat.digits_zero] at h ⊢
      exact h
    rw [Nat.digits_eq_cons_digits_div (by decide) hz,List.sum_cons,sumDigits]
    have h:n/10<10^k:=by rw [pow_succ] at hn; omega
    rw [ih _ h]
def value : ℕ := (10^99*100008)/700007
theorem exact_value : value=142867142757143857132857242856142867142757143857132857242856142867142757143857132857242856142867142 := by decide
theorem answer : (Nat.digits 10 value).sum=440 := by
  rw [←digits_correct 100 value (by rw [exact_value]; decide),exact_value]
  decide

#print axioms digits_correct
#print axioms exact_value
#print axioms answer
end LeanMathProofs.Range1901_1950.N1909
