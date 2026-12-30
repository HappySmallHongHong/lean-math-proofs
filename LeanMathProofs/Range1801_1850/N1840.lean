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
/-! Official HMMT 2025-nov-thmQ2. Original mathematical formalization.
Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2025/nov/thm/problems.pdf#page=1
Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2025/nov/thm/solutions.pdf#page=1 -/
namespace LeanMathProofs.Range1801_1850.N1840
open Finset
theorem partition {α:Type*} [DecidableEq α] (a b c:Finset α) :
 (a∪b∪c).card=(a\b).card+(b\c).card+(c\a).card+(a∩b∩c).card := by
  have eq:a∪b∪c=(a\b)∪(b\c)∪(c\a)∪(a∩b∩c):=by
    ext x; simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]; tauto
  have d1:Disjoint (a\b) (b\c):=by rw [Finset.disjoint_left]; simp; tauto
  have d2:Disjoint ((a\b)∪(b\c)) (c\a):=by rw [Finset.disjoint_left]; simp; tauto
  have d3:Disjoint ((a\b)∪(b\c)∪(c\a)) (a∩b∩c):=by rw [Finset.disjoint_left]; simp; tauto
  rw [eq,Finset.card_union_of_disjoint d3,Finset.card_union_of_disjoint d2,Finset.card_union_of_disjoint d1]
theorem answer {α:Type*} [DecidableEq α] (a b c:Finset α) (hu:(a∪b∪c).card=29)
 (h1:(a\b).card=10) (h2:(b\c).card=8) (h3:(c\a).card=6) : (a∩b∩c).card=5 := by
  have h:=partition a b c
  omega
#print axioms partition
#print axioms answer
end LeanMathProofs.Range1801_1850.N1840
