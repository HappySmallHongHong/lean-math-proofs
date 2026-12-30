import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Equiv.Basic
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
namespace LeanMathProofs.Range1951_2000.N1959
open BigOperators

/-! HMMT November 2026 Guts Q13. Every admissible half has a complementary half. -/
theorem complement_bound (r:Fin 50→ℕ)
 (_ht:∀ i,r i≤25) (hs:∀ i, r i+r (i+25)=20)
 (hlo:∀ i,6≤r i) (hw:∃ i,r i=6) :
 (∀ i,11≤25-r i) ∧ (∃ i,25-r i=11) := by
 constructor
 · intro i;have h:=hs i;have h':=hlo (i+25);omega
 · obtain ⟨i,hi⟩:=hw
   exact ⟨i+25,by have h:=hs i;omega⟩
def red (i:Fin 50) : ℕ := if i.val < 14 ∨ (25 ≤ i.val ∧ i.val < 31) then 1 else 0
def half (i:Fin 50):ℕ := ((List.finRange 25).map fun j=> red (i+⟨j.val,by omega⟩)).sum
theorem witness_total : ((List.finRange 50).map red).sum=20 := by decide
theorem witness_halves : ∀ i:Fin 50,6≤half i ∧ half i≤25 ∧ half i+half (i+25)=20 := by decide
theorem witness_min : half 25=6 := by decide

def realHalf (r:Fin 50→ℕ) (i:Fin 50):ℕ := ∑ j:Fin 25,r (i+Fin.castAdd 25 j)
theorem half_complement (r:Fin 50→ℕ) (i:Fin 50) : realHalf r i+realHalf r (i+25) = ∑ j:Fin 50,r j := by
 have he: (∑ j:Fin 50,r (i+j)) = ∑ j:Fin 50,r j := Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun _=>rfl)
 have h2 : realHalf r (i+25)=∑ j:Fin 25,r (i+Fin.natAdd 25 j) := by
  unfold realHalf
  apply Finset.sum_congr rfl
  intro j _
  rw [add_assoc]
  have hsub:(25:Fin 50)+Fin.castAdd 25 j=Fin.natAdd 25 j := by
   apply Fin.ext
   change (25+j.val)%50=25+j.val
   exact Nat.mod_eq_of_lt (by omega)
  rw [hsub]
 rw [h2]
 unfold realHalf
 exact (Fin.sum_univ_add (a:=25) (b:=25) (fun j=>r (i+j))).symm.trans he
theorem actual_result (r:Fin 50→ℕ) (ht:∑ j:Fin 50,r j=20) (hcap:∀ i, realHalf r i≤25)
 (hmin:∀ i,6≤realHalf r i) (hatt:∃ i,realHalf r i=6) :
 (∀ i,11≤25-realHalf r i) ∧ (∃ i,25-realHalf r i=11) := by
 apply complement_bound (realHalf r) hcap (fun i=>by rw [half_complement,ht]) hmin hatt
#print axioms complement_bound
#print axioms witness_total
#print axioms witness_halves
#print axioms witness_min
#print axioms half_complement
#print axioms actual_result
end LeanMathProofs.Range1951_2000.N1959
