import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic
namespace LeanMathProofs.Range0651_0700.N0699
theorem arithmetic (a b c : ℕ) (ha : a ≤ 7) (hb : b ≤ 7)
    (hc : c ≤ a) (hcb : c ≤ b)
    (h : 2^a + 2^b = 144 + 2^c) : a + b = 8+c := by
  have hfin : ∀ (x y z : Fin 8), z.val ≤ x.val → z.val ≤ y.val →
      2^x.val + 2^y.val = 144 + 2^z.val → x.val+y.val=8+z.val := by decide +kernel
  exact hfin ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ hc hcb h
theorem union_card {α : Type*} [DecidableEq α] (A B : Finset α)
    (h : (A.powerset ∪ B.powerset).card = 144) : (A ∪ B).card=8 := by
  have hI : A.powerset ∩ B.powerset = (A∩B).powerset := by
    ext s; simp [Finset.subset_inter_iff]
  have hab := Finset.card_union_add_card_inter A.powerset B.powerset
  rw [h,hI,Finset.card_powerset,Finset.card_powerset,Finset.card_powerset] at hab
  have hA := Finset.card_le_card (Finset.subset_union_left : A.powerset ⊆ A.powerset ∪ B.powerset)
  have hB := Finset.card_le_card (Finset.subset_union_right : B.powerset ⊆ A.powerset ∪ B.powerset)
  rw [h,Finset.card_powerset] at hA hB
  have ha : A.card ≤ 7 := by
    by_contra! hn
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ A.card by omega)
    norm_num at hp; omega
  have hb : B.card ≤ 7 := by
    by_contra! hn
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ B.card by omega)
    norm_num at hp; omega
  have hc := Finset.card_le_card (Finset.inter_subset_left : A∩B ⊆ A)
  have hd := Finset.card_le_card (Finset.inter_subset_right : A∩B ⊆ B)
  have eq := arithmetic A.card B.card (A∩B).card ha hb hc hd hab.symm
  have hu := Finset.card_union_add_card_inter A B
  omega
#print axioms arithmetic
#print axioms union_card
end LeanMathProofs.Range0651_0700.N0699
