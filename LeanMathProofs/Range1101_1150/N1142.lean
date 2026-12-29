import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! Kurlberg, Lagarias, Pomerance, On sets of integers which are both
sum-free and product-free, Integers 12B (2012/13), Lemma 4.
https://math.colgate.edu/~integers/a4intproc11/a4intproc11.pdf#page=4
For the truncation A(x) of a positive sum-free set, the intersection of
a₁+A(x-a₁) and a₂+A(x-a₂) has size at least
3|A(x)|-x-a₁-a₂. Here x is an integer cutoff (real cutoffs reduce to its floor,
and the resulting integer bound implies the displayed real bound).
-/
namespace LeanMathProofs.Range1101_1150.N1142
open Finset
def Cut (s : Finset ℕ) (x : ℕ) : Finset ℕ := s.filter fun a => a ≤ x
def Shift (s : Finset ℕ) (a x : ℕ) : Finset ℕ :=
  (Cut s (x-a)).image fun t => a+t

theorem cut_card_lower (s : Finset ℕ) (x a : ℕ) :
    (Cut s x).card ≤ (Cut s (x-a)).card + a := by
  have hsub : Cut s (x-a) ⊆ Cut s x := by
    intro z hz
    rw [Cut,mem_filter] at hz
    rw [Cut,mem_filter]
    exact ⟨hz.1,le_trans hz.2 (Nat.sub_le x a)⟩
  have hdiff : Cut s x \ Cut s (x-a) ⊆ Finset.Ioc (x-a) x := by
    intro z hz
    rw [mem_sdiff,Cut,mem_filter,Cut,mem_filter] at hz
    rw [mem_Ioc]
    refine ⟨?_,hz.1.2⟩
    by_contra h
    exact hz.2 ⟨hz.1.1,by omega⟩
  have hcard := card_le_card hdiff
  rw [Nat.card_Ioc] at hcard
  have hsum := card_sdiff_add_card_eq_card hsub
  omega

theorem overlap_bound (s : Finset ℕ) (x a b : ℕ)
    (hpos : ∀ z ∈ s, 0<z)
    (hsf : ∀ u ∈ s, ∀ v ∈ s, u+v∉s)
    (ha : a∈s) (hb : b∈s) :
    (3*(Cut s x).card : ℤ) - x - a - b ≤
      ((Shift s a x ∩ Shift s b x).card : ℤ) := by
  classical
  have hA : Cut s x ⊆ Finset.Icc 1 x := by
    intro z hz
    rw [Cut,mem_filter] at hz
    exact mem_Icc.mpr ⟨hpos z hz.1,hz.2⟩
  have hShift : ∀ c : ℕ, Shift s c x ⊆ Finset.Icc 1 x := by
    intro c z hz
    rw [Shift,mem_image] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    rw [Cut,mem_filter] at hw
    have hp := hpos w hw.1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hd : ∀ c ∈ s, Disjoint (Cut s x) (Shift s c x) := by
    intro c hc
    rw [disjoint_left]
    intro z hz hzs
    rw [Cut,mem_filter] at hz
    rw [Shift,mem_image] at hzs
    obtain ⟨w,hw,rfl⟩ := hzs
    rw [Cut,mem_filter] at hw
    exact hsf c hc w hw.1 hz.1
  have hd' : Disjoint (Cut s x) (Shift s a x ∪ Shift s b x) :=
    disjoint_union_right.mpr ⟨hd a ha,hd b hb⟩
  have H : (Cut s x ∪ (Shift s a x ∪ Shift s b x)).card ≤ (Finset.Icc 1 x).card :=
    card_le_card (union_subset hA (union_subset (hShift a) (hShift b)))
  rw [card_union_of_disjoint hd',Nat.card_Icc] at H
  have hsum := card_union_add_card_inter (Shift s a x) (Shift s b x)
  have hsa : (Shift s a x).card = (Cut s (x-a)).card :=
    card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
  have hsb : (Shift s b x).card = (Cut s (x-b)).card :=
    card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
  have hla := cut_card_lower s x a
  have hlb := cut_card_lower s x b
  omega

#print axioms cut_card_lower
#print axioms overlap_bound
end LeanMathProofs.Range1101_1150.N1142
