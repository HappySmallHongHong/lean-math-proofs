import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Digits
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! Official HMMT 2024-feb-gutsQ17.
    Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2024/feb/guts/problems.pdf#page=3
    Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2024/feb/guts/solutions.pdf#page=7
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1801_1850.N1833
open BigOperators

def pairs : List (ℕ×ℕ) := (List.range 20).flatMap fun a=>(List.range 20).filterMap fun b=>if a<b then some (a+1,b+1) else none
def evenLength (p:ℕ×ℕ) : Bool := decide ((p.2-p.1+1)%2=0)
theorem parity (s t:Finset ℕ) : (((s\t)∪(t\s)).card)%2=(s.card+t.card)%2 := by
  have h1:=Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : s∩t ⊆ s)
  have h2:=Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right : s∩t ⊆ t)
  have e1:s\(s∩t)=s\t := by ext i; simp
  have e2:t\(s∩t)=t\s := by ext i; simp
  rw [e1] at h1; rw [e2] at h2
  have hdis:Disjoint (s\t) (t\s) := by rw [Finset.disjoint_left]; simp; tauto
  rw [Finset.card_union_of_disjoint hdis]; omega
theorem counts : pairs.length=190 ∧ (pairs.filter evenLength).length=100 ∧ (pairs.filter fun p=>!evenLength p).length=90 := by decide
theorem probability : ((100:ℚ)^2+90^2)/190^2=181/361 := by norm_num
#print axioms parity
#print axioms counts
#print axioms probability

end LeanMathProofs.Range1801_1850.N1833
