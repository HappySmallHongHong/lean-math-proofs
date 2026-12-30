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
/-! Official HMMT 2026-nov-gutsQ28. Original mathematical formalization.
Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/guts/problems.pdf#page=5
Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/guts/solutions.pdf#page=20 -/
namespace LeanMathProofs.Range1901_1950.N1912
open BigOperators

theorem answer (q p f:ℚ) (_h0:0≤q) (_h1:q<1) (hFirst:p=(1-q)/100) (hLast:f=(1-q)/100) (hCycle:q=f/6) : p=6/601 := by
  linarith
theorem last_relation (s q f:ℚ) (hp:f=s*(6/7)) (hq:q=s*(1/7)) : q=f/6 := by linarith
theorem uniform_cycle (q p s:ℚ) (hq:0≤q) (hQ:q<1) (h1:p/(1-q)=1/100) (h100:(s*(6/7))/(1-q)=1/100) (hcycle:q=s*(1/7)) : p=6/601 := by
  have hn:1-q≠0:=by linarith
  have hp: p=(1-q)/100 := by have h: p=(1/100)*(1-q):=(div_eq_iff hn).mp h1; linarith
  have hf: s*(6/7)=(1-q)/100 := by have h: s*(6/7)=(1/100)*(1-q):=(div_eq_iff hn).mp h100; linarith
  exact answer q p (s*(6/7)) hq hQ hp hf (last_relation s q _ rfl hcycle)

#print axioms answer
#print axioms last_relation
#print axioms uniform_cycle
end LeanMathProofs.Range1901_1950.N1912
