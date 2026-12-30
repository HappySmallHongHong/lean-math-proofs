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
/-! Official HMMT 2026-nov-gutsQ17. Original mathematical formalization.
Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/guts/problems.pdf#page=3
Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/guts/solutions.pdf#page=10 -/
namespace LeanMathProofs.Range1901_1950.N1906
open BigOperators

def val : List ℕ→ℕ
| []=>0
| d::ds=>d+10*val ds
def allowedDigit (d:ℕ):Prop := 1≤d∧d≤9
instance (d:ℕ):Decidable (allowedDigit d) := by unfold allowedDigit; infer_instance
inductive Reach : List ℕ→Prop
| base (d:ℕ) (h:allowedDigit d) (hd:d%4=0):Reach [d]
| ins (pre post:List ℕ) (d:ℕ) (h:Reach (pre++post)) (hd:allowedDigit d) (hc:val (pre++d::post)%4=0):Reach (pre++d::post)
theorem all_digits (l:List ℕ) (h:Reach l):∀ d∈l,allowedDigit d := by
  induction h with
  | base d hd _ => simpa
  | ins pre post d h hd hc ih =>
    intro x hx
    simp at hx
    rcases hx with h1|h2|h3
    · exact ih x (by simp [h1])
    · exact h2 ▸ hd
    · exact ih x (by simp [h3])
theorem divisible (l:List ℕ) (h:Reach l):val l%4=0 := by
  cases h with
  | base d _ hd => simpa [val] using hd
  | ins _ _ _ _ _ hc=>exact hc
theorem nonempty (l:List ℕ) (h:Reach l):l≠[] := by cases h <;> simp
theorem head4 (l:List ℕ) (h:Reach l) : ∀ d ds,l=d::ds→d%4=0 := by
  induction h with
  | base d hd h4 =>
    intro x xs he; cases he; exact h4
  | ins pre post y h hy hc ih =>
    intro d ds he
    cases pre with
    | nil =>
      cases post with
      | nil => exact False.elim (nonempty [] h rfl)
      | cons x xs =>
        have hx:=ih x xs rfl
        have hval:=divisible (x::xs) h
        simp [val] at hc hval
        cases he
        omega
    | cons x xs =>
      have hx:=ih x (xs++post) rfl
      cases he
      exact hx
theorem four_spec (a b c d:ℕ) : Reach [d,c,b,a] ↔ allowedDigit a∧allowedDigit b∧allowedDigit c∧allowedDigit d∧d%4=0∧c%2=0 := by
  constructor
  · intro h
    have hd:=all_digits _ h
    have he:=head4 _ h d [c,b,a] rfl
    have hf:=divisible _ h
    norm_num [val] at hf
    refine ⟨hd a (by simp),hd b (by simp),hd c (by simp),hd d (by simp),he,?_⟩
    omega
  · rintro ⟨ha,hb,hc,hd,he,hf⟩
    have h0:Reach [d]:=Reach.base d hd he
    have h1:Reach [d,c]:=Reach.ins [d] [] c h0 hc (by simp [val]; omega)
    have h2:Reach [d,c,b]:=Reach.ins [d,c] [] b h1 hb (by simp [val]; omega)
    exact Reach.ins [d,c,b] [] a h2 ha (by simp [val]; omega)
theorem count_digits : ((List.range 10).filter fun d=>decide (allowedDigit d ∧ d%4=0)).length=2 ∧ ((List.range 10).filter fun c=>decide (allowedDigit c ∧ c%2=0)).length=4 := by
  unfold allowedDigit; decide
theorem answer : (2:ℕ)*4*9*9=648 := by decide

#print axioms all_digits
#print axioms divisible
#print axioms nonempty
#print axioms head4
#print axioms four_spec
#print axioms count_digits
#print axioms answer
end LeanMathProofs.Range1901_1950.N1906
