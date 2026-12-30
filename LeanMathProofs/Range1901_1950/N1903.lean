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
/-! Official HMMT 2026-nov-gutsQ9. Original mathematical formalization.
Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/guts/problems.pdf#page=2
Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/guts/solutions.pdf#page=5 -/
namespace LeanMathProofs.Range1901_1950.N1903
open BigOperators

def comp (i:Fin 16):Fin 16 := ⟨if i.val%2=0 then i.val+1 else i.val-1,by have h:=i.isLt; split_ifs <;> omega⟩
theorem comp_ne (i:Fin 16) : comp i≠i := by
  intro h
  have he:=congrArg Fin.val h
  unfold comp at he
  simp only at he
  split_ifs at he <;> omega
theorem comp_involutive : Function.Involutive comp := by
  intro x
  apply Fin.ext
  unfold comp
  simp only [Fin.val_mk]
  split_ifs <;> omega
def allowed (m:Fin 16):Finset (Fin 16) := (Finset.univ.erase m).erase (comp m)
theorem allowed_card (m:Fin 16):(allowed m).card=14 := by
  have hm:m∈(Finset.univ:Finset (Fin 16)):=Finset.mem_univ _
  have hc:comp m∈Finset.univ.erase m:=Finset.mem_erase.mpr ⟨comp_ne m,Finset.mem_univ _⟩
  unfold allowed
  rw [Finset.card_erase_of_mem hc,Finset.card_erase_of_mem hm,Finset.card_univ,Fintype.card_fin]
theorem subtotal (m:Fin 16):(∑ x ∈ allowed m,((allowed m).erase x).card)=182 := by
  calc
    _ = ∑ _x ∈ allowed m,13 := Finset.sum_congr rfl (fun x hx=>by rw [Finset.card_erase_of_mem hx,allowed_card])
    _ = 182 := by rw [Finset.sum_const,smul_eq_mul,allowed_card]
theorem total : (∑ m:Fin 16, (∑ x ∈ allowed m,((allowed m).erase x).card))=2912 := by
  simp only [subtotal,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
theorem probability : (2912:ℚ)/(16*15*14)=13/15 := by norm_num

#print axioms comp_ne
#print axioms comp_involutive
#print axioms allowed_card
#print axioms subtotal
#print axioms total
#print axioms probability
end LeanMathProofs.Range1901_1950.N1903
