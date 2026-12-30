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
/-! Official HMMT 2025-nov-gutsQ9.
    Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2025/nov/guts/problems.pdf#page=2
    Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2025/nov/guts/solutions.pdf#page=5
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1801_1850.N1845
open BigOperators

open Finset
theorem increasing_lb (f:Fin 30→ℕ) (hmono:StrictMono f) (hpos:∀ i,0<f i) : ∀ i:Fin 30,i.val+1≤f i := by
  intro i
  have h : ∀ j:ℕ,(hj:j<30)→j+1≤f ⟨j,hj⟩ := by
    intro j; induction j with
    | zero => intro hj; exact hpos ⟨0,hj⟩
    | succ j ih =>
      intro hj
      have hj':j<30:=by omega
      have hl:=ih hj'
      have hh:=hmono (show (⟨j,hj'⟩:Fin 30)<⟨j+1,hj⟩ by exact Nat.lt_succ_self _)
      omega
  exact h i.val i.isLt
theorem lower (s t:Finset ℕ) (hs:s.card=15) (ht:t.card=15) (hd:Disjoint s t) (hpos:∀ i ∈ s ∪ t, 0 < i) (heq : (∑ i ∈ s, i)=(∑ i ∈ t, i)) : 233≤(∑ i ∈ s, i) := by
  have hc:(s∪t).card=30:=by rw [Finset.card_union_of_disjoint hd,hs,ht]
  let f:Fin 30↪o ℕ:=(s∪t).orderEmbOfFin hc
  have hposf:∀ i,0<f i:=fun i=>hpos _ (Finset.orderEmbOfFin_mem _ _ _)
  have hb:∀ i:Fin 30,i.val+1≤f i:=increasing_lb f f.strictMono hposf
  have hsum:(∑ i : Fin 30, (i.val+1))≤∑ i : Fin 30, f i:=Finset.sum_le_sum (fun i _=>hb i)
  have he:(∑ i : Fin 30, f i)=∑ i ∈ s ∪ t, i := by
    rw [←Finset.map_orderEmbOfFin_univ _ hc,Finset.sum_map]
    rfl
  rw [he,Finset.sum_union hd] at hsum
  have h465:(∑ i : Fin 30, (i.val+1))=465:=by decide
  rw [h465] at hsum; omega
def s : Finset ℕ := {1,2,3,4,5,6,8,22,23,24,25,26,27,28,29}
def t : Finset ℕ := {7,9,10,11,12,13,14,15,16,17,18,19,20,21,31}
theorem witness : s.card=15 ∧ t.card=15 ∧ Disjoint s t ∧ (∀ i ∈ s ∪ t, 0 < i) ∧ (∑ i ∈ s, i)=233 ∧ (∑ i ∈ t, i)=233 := by decide
#print axioms increasing_lb
#print axioms lower
#print axioms witness

end LeanMathProofs.Range1801_1850.N1845
