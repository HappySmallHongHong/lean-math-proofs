import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! On sets whose subsets have integer mean, Integers 21 (2021), A79,
Lemma 1, first conclusion p.3.
https://campus.lakeforest.edu/trevino/OnSetsWithIntegerMean.pdf#page=3
Every element of an m-element balanced integer set is congruent to every
other modulo lcm(1,...,m-1). We prove the exact universal divisibility
characterization underlying this congruence: for every 1≤k<m, k|a-b.
The separate maximal-sum assertion of Lemma 1 is not claimed. -/
namespace LeanMathProofs.Range1151_1200.N1158
open Finset

def Balanced (A : Finset ℤ) : Prop :=
  ∀ B ⊆ A, (B.card : ℤ) ∣ ∑ b ∈ B, b

theorem pairwise_dvd (A : Finset ℤ) (hA : Balanced A)
    {a b : ℤ} (ha : a∈A) (hb : b∈A) {k : ℕ} (hk : 0<k) (hk' : k<A.card) :
    (k : ℤ) ∣ a-b := by
  by_cases hab : a=b
  · simp [hab]
  have hb' : b∈A.erase a := mem_erase.mpr ⟨Ne.symm hab,hb⟩
  have hcard : (A.erase a |>.erase b).card = A.card-2 := by
    rw [card_erase_of_mem hb',card_erase_of_mem ha]
    omega
  have hle : k-1 ≤ (A.erase a |>.erase b).card := by omega
  obtain ⟨B,hB,hBc⟩ := exists_subset_card_eq hle
  have hBa : a∉B := by intro h; exact (not_mem_erase a A) (mem_of_mem_erase (hB h))
  have hBb : b∉B := by intro h; exact not_mem_erase b (A.erase a) (hB h)
  have hBA : B ⊆ A := fun z hz => mem_of_mem_erase (mem_of_mem_erase (hB hz))
  have h1 := hA (insert a B) (insert_subset ha hBA)
  have h2 := hA (insert b B) (insert_subset hb hBA)
  rw [card_insert_of_not_mem hBa,sum_insert hBa,hBc,Nat.sub_add_cancel (by omega : 1≤k)] at h1
  rw [card_insert_of_not_mem hBb,sum_insert hBb,hBc,Nat.sub_add_cancel (by omega : 1≤k)] at h2
  have h := dvd_sub h1 h2
  convert h using 1; ring

theorem pairwise_modeq (A : Finset ℤ) (hA : Balanced A)
    {a b : ℤ} (ha : a∈A) (hb : b∈A) {k : ℕ} (hk : 0<k) (hk' : k<A.card) :
    a ≡ b [ZMOD (k : ℤ)] := by
  apply Int.modEq_iff_dvd.mpr
  exact pairwise_dvd A hA hb ha hk hk'

theorem pairwise_lcm (A : Finset ℤ) (hA : Balanced A)
    {a b : ℤ} (ha : a∈A) (hb : b∈A) :
    a ≡ b [ZMOD (Finset.Icc 1 (A.card-1)).lcm (fun k : ℕ => (k:ℤ))] := by
  apply Int.modEq_iff_dvd.mpr
  apply Finset.lcm_dvd
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hpos : 0<k := by omega
  have hlt : k<A.card := by omega
  exact pairwise_dvd A hA hb ha hpos hlt

#print axioms pairwise_lcm
#print axioms pairwise_dvd
#print axioms pairwise_modeq
end LeanMathProofs.Range1151_1200.N1158
