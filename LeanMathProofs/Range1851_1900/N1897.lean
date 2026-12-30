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
/-! Official HMMT 2026-nov-genQ1. Original mathematical formalization.
Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/gen/problems.pdf#page=1
Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/gen/solutions.pdf#page=1 -/
namespace LeanMathProofs.Range1851_1900.N1897
open BigOperators

def adj (a b:ℕ):Prop := a+3=b∨b+3=a∨a+5=b∨b+5=a
theorem unique (a b c d:ℕ) (ha:1≤a∧a≤9) (hb:1≤b∧b≤9) (hc:1≤c∧c≤9) (hd:1≤d∧d≤9)
 (h1:adj 6 a) (h2:adj a 8) (h3:adj 8 b) (h4:adj b c) (h5:adj c 7) (h6:adj 7 d) (h7:adj d 5) :
 a=3 ∧ b=5 ∧ c=2 ∧ d=2 := by
  unfold adj at *
  omega
theorem answer (a b c d:ℕ) (ha:1≤a∧a≤9) (hb:1≤b∧b≤9) (hc:1≤c∧c≤9) (hd:1≤d∧d≤9)
 (h1:adj 6 a) (h2:adj a 8) (h3:adj 8 b) (h4:adj b c) (h5:adj c 7) (h6:adj 7 d) (h7:adj d 5) :
 6+a+8+b+c+7+d+5=38 := by
  have hh:=unique a b c d ha hb hc hd h1 h2 h3 h4 h5 h6 h7
  omega
theorem witness : adj 6 3 ∧ adj 3 8 ∧ adj 8 5 ∧ adj 5 2 ∧ adj 2 7 ∧ adj 7 2 ∧ adj 2 5 := by unfold adj; decide

#print axioms unique
#print axioms answer
#print axioms witness
end LeanMathProofs.Range1851_1900.N1897
