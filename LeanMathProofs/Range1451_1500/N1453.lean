import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
open scoped BigOperators

namespace LeanMathProofs.Range1451_1500.N1453
/-! UKMT Junior Mathematical Olympiad 2024 B6. Pair each integer from 1 through 2n into n pairs, every pair sum divisible by 3. A fixed-point-free involution on Fin (2n) encodes pairing with label i+1.
Official problem: https://ukmt.org.uk/wp-content/uploads/2024/06/JMO-2024-Questions.pdf#page=3 -/
def pairOK {n : ℕ} (f : Fin (2*n) → Fin (2*n)) : Prop :=
    Function.Involutive f ∧ (∀ i, f i≠i) ∧
    ∀ i, (i.val+1+(f i).val+1)%3=0
theorem necessary (n : ℕ) (f : Fin (2*n) → Fin (2*n)) (h : pairOK f) :
    n%3=0 ∨ n%3=1 := by
  classical
  let e : Fin (2*n) ≃ Fin (2*n) := ⟨f,f,h.1,h.1⟩
  have hr (i : Fin (2*n)) : 3∣i.val+1+(f i).val+1 := Nat.dvd_iff_mod_eq_zero.mpr (h.2.2 i)
  have hs : 3 ∣ ∑ i : Fin (2*n), (i.val+1+(f i).val+1) := Finset.dvd_sum (fun i _ => hr i)
  have hp : (∑ i : Fin (2*n), ((f i).val+1)) = ∑ i : Fin (2*n), (i.val+1) := by
    exact Equiv.sum_comp e (fun i : Fin (2*n) => i.val+1)
  have hsum : (∑ i : Fin (2*n), (i.val+1)) = n*(2*n+1) := by
    rw [Finset.sum_add_distrib]
    rw [show (∑ i : Fin (2*n), i.val)=∑ i ∈ Finset.range (2*n), i from Fin.sum_univ_eq_sum_range (fun i : ℕ => i) (2*n)]
    simp [Finset.sum_range_id]
    rw [show 2*n*(2*n-1)=2*(n*(2*n-1)) by ring]
    simp
    by_cases hn : n=0
    · subst n; simp
    · calc n*(2*n-1)+2*n = n*((2*n-1)+2) := by ring
           _ = n*(2*n+1) := by congr 1; omega
  have hsplit : (∑ i : Fin (2*n), (i.val+1+(f i).val+1)) =
      (∑ i : Fin (2*n), (i.val+1))+(∑ i : Fin (2*n), ((f i).val+1)) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi; omega
  rw [hsplit, hp, hsum] at hs
  have he := Nat.dvd_iff_mod_eq_zero.mp hs
  have hm : n*(2*n+1)%3=0 := by omega
  rw [Nat.mul_mod] at hm
  have hr : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases hr with h0|h1|h2
  · exact Or.inl h0
  · exact Or.inr h1
  · have hq : (2*n+1)%3=2 := by omega
    rw [h2,hq] at hm
    norm_num at hm
def mirror {n : ℕ} (i : Fin (2*n)) : Fin (2*n) := ⟨2*n-1-i.val,by omega⟩
theorem mirror_good (n : ℕ) (hn : n%3=1) : pairOK (@mirror n) := by
  refine ⟨?_,?_,?_⟩
  · intro i; apply Fin.ext; unfold mirror; simp; omega
  · intro i h; have h' := congrArg Fin.val h; unfold mirror at h'; simp at h'; omega
  · intro i; unfold mirror; simp; omega
def blockSwap (x : ℕ) : ℕ :=
  6*(x/6)+ (![1,0,5,4,3,2] : Fin 6→ℕ) ⟨x%6,Nat.mod_lt _ (by decide)⟩
theorem block_props (x : ℕ) :
    blockSwap x/6=x/6 ∧ blockSwap x%6<6 ∧
    blockSwap (blockSwap x)=x ∧ blockSwap x≠x ∧
    (x+1+blockSwap x+1)%3=0 := by
  have h : x%6<6 := Nat.mod_lt _ (by decide)
  interval_cases z : x%6 <;> simp [blockSwap,z,Fin.isValue] <;> omega
def block {n : ℕ} (hn : n%3=0) (i : Fin (2*n)) : Fin (2*n) :=
    ⟨blockSwap i.val,by
      have h := block_props i.val
      have hi := i.isLt
      omega⟩
theorem block_good (n : ℕ) (hn : n%3=0) : pairOK (block hn) := by
  refine ⟨?_,?_,?_⟩
  · intro i; apply Fin.ext; exact (block_props i.val).2.2.1
  · intro i h; exact (block_props i.val).2.2.2.1 (congrArg Fin.val h)
  · intro i; exact (block_props i.val).2.2.2.2
theorem classify (n : ℕ) :
    (∃ f : Fin (2*n) → Fin (2*n), pairOK f) ↔ n%3=0 ∨ n%3=1 := by
  constructor
  · rintro ⟨f,h⟩; exact necessary n f h
  · rintro (h|h)
    · exact ⟨block h,block_good n h⟩
    · exact ⟨mirror,mirror_good n h⟩
#print axioms necessary
#print axioms mirror_good
#print axioms block_props
#print axioms block_good
#print axioms classify
end LeanMathProofs.Range1451_1500.N1453
