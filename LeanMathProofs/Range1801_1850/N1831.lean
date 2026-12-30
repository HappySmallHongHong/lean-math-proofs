import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Digits
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs

set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! Official HMMT 2024-feb-gutsQ3.
    Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2024/feb/guts/problems.pdf#page=1
    Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2024/feb/guts/solutions.pdf#page=1
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1801_1850.N1831
open BigOperators

def pairNat (i:ℕ) : ℕ := if i%6=0 then i+1 else if i%6=1 then i-1 else if i%6=2 then i+3 else if i%6=3 then i+1 else if i%6=4 then i-1 else i-3
theorem pair_props (n i:ℕ) (hn:n%6=0∨n%6=2) (hi:i<n) : pairNat i<n ∧ pairNat (pairNat i)=i ∧ pairNat i≠i ∧ (i+1+pairNat i+1)%3=0 := by
  have hr:i%6=0∨i%6=1∨i%6=2∨i%6=3∨i%6=4∨i%6=5:=by omega
  rcases hr with h|h|h|h|h|h
  · have hpair:pairNat i=i+1:=by unfold pairNat; split_ifs <;> omega
    have hh:(i+1)%6=1:=by omega
    have hnext:pairNat (i+1)=(i+1)-1:=by unfold pairNat; split_ifs <;> omega
    rw [hpair,hnext]
    omega
  · have hpair:pairNat i=i-1:=by unfold pairNat; split_ifs <;> omega
    have hh:(i-1)%6=0:=by omega
    have hnext:pairNat (i-1)=(i-1)+1:=by unfold pairNat; split_ifs <;> omega
    rw [hpair,hnext]
    omega
  · have hpair:pairNat i=i+3:=by unfold pairNat; split_ifs <;> omega
    have hh:(i+3)%6=5:=by omega
    have hnext:pairNat (i+3)=(i+3)-3:=by unfold pairNat; split_ifs <;> omega
    rw [hpair,hnext]
    omega
  · have hpair:pairNat i=i+1:=by unfold pairNat; split_ifs <;> omega
    have hh:(i+1)%6=4:=by omega
    have hnext:pairNat (i+1)=(i+1)-1:=by unfold pairNat; split_ifs <;> omega
    rw [hpair,hnext]
    omega
  · have hpair:pairNat i=i-1:=by unfold pairNat; split_ifs <;> omega
    have hh:(i-1)%6=3:=by omega
    have hnext:pairNat (i-1)=(i-1)+1:=by unfold pairNat; split_ifs <;> omega
    rw [hpair,hnext]
    omega
  · have hpair:pairNat i=i-3:=by unfold pairNat; split_ifs <;> omega
    have hh:(i-3)%6=2:=by omega
    have hnext:pairNat (i-3)=(i-3)+3:=by unfold pairNat; split_ifs <;> omega
    rw [hpair,hnext]
    omega
def Pairing (n:ℕ) : Prop := ∃ f:Fin n→Fin n,Function.Involutive f ∧ (∀ i,f i≠i ∧ (i.val+1+(f i).val+1)%3=0)
theorem sufficient (n:ℕ) (hn:n%6=0∨n%6=2) : Pairing n := by
  let f : Fin n→Fin n := fun i=>⟨pairNat i.val,(pair_props n i.val hn i.isLt).1⟩
  refine ⟨f,?_,?_⟩
  · intro i; apply Fin.ext; exact (pair_props n i.val hn i.isLt).2.1
  · intro i; have h:=pair_props n i.val hn i.isLt
    exact ⟨fun he=>h.2.2.1 (congrArg Fin.val he),h.2.2.2⟩
theorem tri_twice (n:ℕ) : 2*(∑ i∈Finset.range n,(i+1))=n*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ]; nlinarith
theorem necessary (n:ℕ) (he:n%2=0) (h:Pairing n) : n%6=0∨n%6=2 := by
  rcases h with ⟨f,hf,hp⟩
  let e : Equiv.Perm (Fin n) := ⟨f,f,hf,hf⟩
  have hs : (∑ i : Fin n, ((i.val+1)+((f i).val+1))) = 2*(∑ i : Fin n, (i.val+1)) := by
    rw [Finset.sum_add_distrib]
    have hh : (∑ i : Fin n, ((f i).val+1))=(∑ i : Fin n, (i.val+1)) := Equiv.sum_comp e (fun i:Fin n=>i.val+1)
    rw [hh]; ring
  have hd : 3 ∣ (∑ i : Fin n, ((i.val+1)+((f i).val+1))) := by
    apply Finset.dvd_sum; intro i _; exact Nat.dvd_of_mod_eq_zero (by have := (hp i).2; omega)
  rw [hs] at hd
  have hsum : (∑ i : Fin n, (i.val+1)) = ∑ i ∈ Finset.range n, (i+1) := Fin.sum_univ_eq_sum_range (fun i : ℕ => i+1) n
  rw [hsum,tri_twice] at hd
  have hmod : (n*(n+1))%3=0:=Nat.mod_eq_zero_of_dvd hd
  rw [Nat.mul_mod] at hmod
  have hh:n%3<3:=Nat.mod_lt _ (by decide)
  interval_cases h:n%3 <;> omega
theorem classification (n:ℕ) (he:n%2=0) : Pairing n ↔ n%6=0∨n%6=2 := ⟨necessary n he,sufficient n⟩
theorem answer : ((List.range 2025).filter fun n=>decide (0<n ∧ n%2=0 ∧ (n%6=0∨n%6=2))).length=675 := by decide
#print axioms pair_props
#print axioms sufficient
#print axioms tri_twice
#print axioms necessary
#print axioms classification
#print axioms answer

end LeanMathProofs.Range1801_1850.N1831
