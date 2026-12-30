import Mathlib
/-! JCMCC131-06 Proposition2.2 PDF p4: staircase shift for
k-minimal-difference partitions, exact inverse and weight transform.
Ascending convention (reverse the source decreasing parts). -/
namespace LeanMathProofs.Range1801_1850.N1827
open scoped BigOperators
def ordinary {r : Nat} (p : Fin r → Nat) : Prop := (∀ i, 0<p i) ∧ ∀ i j, i≤j → p i≤p j
def minimal (k : Nat) {r : Nat} (p : Fin r → Nat) : Prop :=
  (∀ i, k*i.val < p i) ∧ ∀ i j, i≤j → p i + k*(j.val-i.val) ≤ p j
def shift (k : Nat) {r : Nat} (p : Fin r → Nat) : Fin r → Nat := fun i => p i+k*i.val
def unshift (k : Nat) {r : Nat} (p : Fin r → Nat) : Fin r → Nat := fun i => p i-k*i.val
theorem shift_valid {r k : Nat} {p : Fin r → Nat} (hp : ordinary p) : minimal k (shift k p) := by
  refine ⟨fun i => by unfold shift; have := hp.1 i; omega,?_⟩
  intro i j h
  have hm := hp.2 i j h
  have hv : k*i.val + k*(j.val-i.val)=k*j.val := by rw [← Nat.mul_add, Nat.add_sub_of_le h]
  unfold shift; omega
theorem unshift_valid {r k : Nat} {p : Fin r → Nat} (hp : minimal k p) : ordinary (unshift k p) := by
  refine ⟨fun i => by unfold unshift; have := hp.1 i; omega,?_⟩
  intro i j h
  have hm := hp.2 i j h
  have hi := hp.1 i
  have hj := hp.1 j
  have hv : k*i.val + k*(j.val-i.val)=k*j.val := by rw [← Nat.mul_add,Nat.add_sub_of_le h]
  unfold unshift; omega
theorem inverses {r k : Nat} (p : Fin r → Nat) :
    unshift k (shift k p)=p ∧ (minimal k p → shift k (unshift k p)=p) := by
  constructor
  · funext i; simp [shift,unshift]
  · intro h;funext i; unfold shift unshift;have := h.1 i;omega
theorem weight {r k : Nat} (p : Fin r → Nat) :
    (∑ i, shift k p i) = (∑ i,p i)+k*∑ i : Fin r,i.val := by
  simp [shift,Finset.sum_add_distrib,Finset.mul_sum]
theorem witness : (List.finRange 3).map (shift 2 fun i => i.val+1)=[1,4,7] := by decide
theorem source_weight {r k : Nat} (p : Fin r → Nat) :
    (∑ i, shift k p i) = (∑ i,p i)+k*(r*(r-1)/2) := by
  have hs : (∑ i : Fin r,i.val) = r*(r-1)/2 := (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) r).trans (Finset.sum_range_id r)
  rw [weight,hs]
theorem adjacent_prefix_gap {r k : Nat} (f : Nat → Nat) (h : ∀ i, i+1<r → f i+k≤f (i+1))
    (i d : Nat) (hi : i+d<r) : f i + k*d ≤ f (i+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have a := ih (by omega)
    have b := h (i+d) (by omega)
    rw [Nat.mul_succ,show i+(d+1)=i+d+1 by omega]
    omega
#print axioms LeanMathProofs.Range1801_1850.N1827.shift_valid
#print axioms LeanMathProofs.Range1801_1850.N1827.unshift_valid
#print axioms LeanMathProofs.Range1801_1850.N1827.inverses
#print axioms LeanMathProofs.Range1801_1850.N1827.weight
#print axioms LeanMathProofs.Range1801_1850.N1827.witness
#print axioms LeanMathProofs.Range1801_1850.N1827.source_weight
#print axioms LeanMathProofs.Range1801_1850.N1827.adjacent_prefix_gap
end LeanMathProofs.Range1801_1850.N1827
