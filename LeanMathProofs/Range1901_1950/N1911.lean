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
/-! Official HMMT 2026-nov-thmQ4. Original mathematical formalization.
Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/thm/problems.pdf#page=1
Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/thm/solutions.pdf#page=3 -/
namespace LeanMathProofs.Range1901_1950.N1911
open BigOperators

theorem prefix_closed (s:ℕ→ℕ) (h0:s 0=1) (hr:∀ n,s (n+1)=(n+3)*s n) : ∀ n,2*s n=Nat.factorial (n+2) := by
  intro n; induction n with
  | zero => rw [h0]; decide
  | succ n ih =>
    rw [hr, Nat.factorial_succ,←ih]
    ring
theorem answer (x s:ℕ→ℕ) (h0:s 0=1) (hx:∀ n,x (n+1)=(n+2)*s n) (hs:∀ n,s (n+1)=s n+x (n+1)) : x 2025=1013*Nat.factorial 2026 := by
  have hh:∀ n,s (n+1)=(n+3)*s n:=by intro n; rw [hs,hx]; ring
  have h:=prefix_closed s h0 hh 2024
  rw [hx]
  change 2026*s 2024=1013*Nat.factorial 2026
  rw [←h]
  ring

#print axioms prefix_closed
#print axioms answer
end LeanMathProofs.Range1901_1950.N1911
