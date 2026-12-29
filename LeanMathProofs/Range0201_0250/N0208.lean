import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
namespace LeanMathProofs.Range0201_0250.N0208
-- In the interval 1..999, these are precisely the numbers whose leading digit is 2.
def leadingTwo (i : ℕ) : Prop :=
    i=2∨(20≤i∧i≤29)∨(200≤i∧i≤299)
instance (i : ℕ) : Decidable (leadingTwo i) := by unfold leadingTwo; infer_instance
def countTwo (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter leadingTwo).card
private theorem count_formula (n : ℕ) (hn : 100≤n) :
    countTwo n=11+(min n 299+1-200) := by
  have he : (Finset.Icc 1 n).filter leadingTwo =
      ({2} : Finset ℕ) ∪ Finset.Icc 20 29 ∪ Finset.Icc 200 (min n 299) := by
    ext i
    simp [leadingTwo]
    omega
  have hd1 : Disjoint ({2} : Finset ℕ) (Finset.Icc 20 29) := by
    rw [Finset.disjoint_left]
    simp
  have hd2 : Disjoint (({2} : Finset ℕ) ∪ Finset.Icc 20 29) (Finset.Icc 200 (min n 299)) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp at hi hj
    omega
  unfold countTwo
  rw [he,Finset.card_union_of_disjoint hd2,Finset.card_union_of_disjoint hd1]
  simp
def answers (n : ℕ) : Prop :=
  n=110∨n=121∨n=132∨n=143∨n=154∨n=165∨n=176∨n=187∨n=198∨
  n=235∨n=282∨n=333∨n=444∨n=555∨n=666∨n=777∨n=888∨n=999
instance (n : ℕ) : Decidable (answers n) := by unfold answers; infer_instance
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem certificate : ∀ i : Fin 1000, 100≤i.val →
    ((11+(min i.val 299+1-200)∣i.val) ↔ answers i.val) := by decide
theorem bmo2022_r1_q1 (n : ℕ) (hn : 100≤n) (hn' : n<1000) :
    (∃ k : ℕ, 0<k ∧ countTwo n*k=n) ↔ answers n := by
  rw [count_formula n hn]
  constructor
  · rintro ⟨k,hk,he⟩
    exact (certificate ⟨n,hn'⟩ hn).mp ⟨k,he.symm⟩
  · intro h
    obtain ⟨k,hk⟩ := (certificate ⟨n,hn'⟩ hn).mpr h
    refine ⟨k,?_,hk.symm⟩
    by_contra! hz
    simp [show k=0 by omega] at hk
    omega
#print axioms bmo2022_r1_q1
end LeanMathProofs.Range0201_0250.N0208
