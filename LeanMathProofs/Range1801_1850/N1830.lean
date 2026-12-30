import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Digits
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! Official HMMT 2024-nov-thmQ5.
    Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2024/nov/thm/problems.pdf#page=1
    Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2024/nov/thm/solutions.pdf#page=3
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1801_1850.N1830
open BigOperators

def legal (cap:ℕ) : List ℕ→Prop
| []=>True
| d::ds=>0<d ∧ d≤cap ∧ legal (d/2) ds
def bound : ℕ→ℕ→ℕ | 0,_=>0 | k+1,c=>c+bound k (c/2)
theorem legal_mono (c d:ℕ) (hc:c≤d) (l:List ℕ) (h:legal c l) : legal d l := by
  cases l with
  | nil => trivial
  | cons x xs => exact ⟨h.1,h.2.1.trans hc,h.2.2⟩
theorem upper (k cap:ℕ) (l:List ℕ) (hc:cap<2^k) (hl:legal cap l) : l.sum≤bound k cap := by
  induction k generalizing cap l with
  | zero =>
    have h0:cap=0:=by omega
    subst cap; cases l with
    | nil => simp [bound]
    | cons d ds => exact False.elim (by have h1:=hl.1; have h2:=hl.2.1; omega)
  | succ k ih =>
    cases l with
    | nil => simp
    | cons d ds =>
      have hle:d≤cap:=hl.2.1
      have hsub:legal (cap/2) ds:=legal_mono _ _ (Nat.div_le_div_right hle) _ hl.2.2
      have hb:cap/2<2^k:=by rw [pow_succ] at hc; omega
      have hsum:=ih (cap/2) ds hb hsub
      simp [bound,List.sum_cons]; omega
theorem max_sum (l:List ℕ) (h:legal 100 l) : l.sum≤197 := by
  have h':=upper 7 100 l (by decide) h
  norm_num [bound] at h'; exact h'
theorem witness : legal 100 [100,50,25,12,6,3,1] ∧ ([100,50,25,12,6,3,1]:List ℕ).sum=197 := by norm_num [legal]
#print axioms legal_mono
#print axioms upper
#print axioms max_sum
#print axioms witness

end LeanMathProofs.Range1801_1850.N1830
