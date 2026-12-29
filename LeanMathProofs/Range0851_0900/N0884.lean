import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
open scoped BigOperators
namespace LeanMathProofs.Range0851_0900.N0884
abbrev Input (n : ℕ) := Fin n ⊕ Fin n

/-- Two ordered complementary arrays cannot have both entries in the lower half at one index. -/
theorem low_impossible {n : ℕ} (f : Input n → Fin (n+n))
    (hf : Function.Injective f)
    (ha : StrictMono (fun i => f (Sum.inl i)))
    (hb : StrictAnti (fun i => f (Sum.inr i)))
    (i : Fin n) :
    ¬ ((f (Sum.inl i)).val<n ∧ (f (Sum.inr i)).val<n) := by
  rintro ⟨hl,hr⟩
  let emb : Fin (i.val+1) ⊕ Fin (n-i.val) → Input n := fun j =>
    match j with
    | Sum.inl j => Sum.inl ⟨j.val,by omega⟩
    | Sum.inr j => Sum.inr ⟨i.val+j.val,by omega⟩
  have hemb : Function.Injective emb := by
    intro j k h
    rcases j with j|j <;> rcases k with k|k
    · simp [emb] at h
      exact congrArg Sum.inl (Fin.ext h)
    · simp [emb] at h
    · simp [emb] at h
    · simp [emb] at h
      exact congrArg Sum.inr (Fin.ext h)
  have hlow : ∀ j, (f (emb j)).val<n := by
    intro j
    rcases j with j|j
    · have hj : (⟨j.val,by omega⟩ : Fin n) ≤ i := by exact Fin.le_iff_val_le_val.mpr (by change j.val ≤ i.val; omega)
      exact lt_of_le_of_lt (ha.monotone hj) hl
    · have hj : i ≤ (⟨i.val+j.val,by omega⟩ : Fin n) := by exact Fin.le_iff_val_le_val.mpr (by change i.val ≤ i.val+j.val; omega)
      exact lt_of_le_of_lt (hb.antitone hj) hr
  let g : Fin (i.val+1) ⊕ Fin (n-i.val) → Fin n := fun j => ⟨(f (emb j)).val,hlow j⟩
  have hg : Function.Injective g := by
    intro j k h
    have hh : (g j).val=(g k).val := congrArg Fin.val h
    change (f (emb j)).val=(f (emb k)).val at hh
    exact hemb (hf (Fin.ext hh))
  have hc := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_sum,Fintype.card_fin] at hc
  omega

theorem one_each_half {n : ℕ} (e : Input n ≃ Fin (n+n))
    (ha : StrictMono (fun i => e (Sum.inl i)))
    (hb : StrictAnti (fun i => e (Sum.inr i)))
    (i : Fin n) :
    ((e (Sum.inl i)).val<n ∧ n≤(e (Sum.inr i)).val) ∨
      (n≤(e (Sum.inl i)).val ∧ (e (Sum.inr i)).val<n) := by
  have hlo := low_impossible e e.injective ha hb i
  have hhi : ¬ (n≤(e (Sum.inl i)).val ∧ n≤(e (Sum.inr i)).val) := by
    rintro ⟨h1,h2⟩
    let f : Input n → Fin (n+n) := fun x => (e ((Equiv.sumComm (Fin n) (Fin n)) x)).rev
    have hf : Function.Injective f := Fin.rev_injective.comp (e.injective.comp (Equiv.sumComm _ _).injective)
    have hmono : StrictMono (fun j => f (Sum.inl j)) := by
      intro j k hj
      change (e (Sum.inr j)).rev < (e (Sum.inr k)).rev
      rw [Fin.rev_lt_rev]
      exact hb hj
    have hanti : StrictAnti (fun j => f (Sum.inr j)) := by
      intro j k hj
      change (e (Sum.inl k)).rev < (e (Sum.inl j)).rev
      rw [Fin.rev_lt_rev]
      exact ha hj
    apply low_impossible f hf hmono hanti i
    constructor
    · change (e (Sum.inr i)).rev.val<n
      rw [Fin.val_rev]
      omega
    · change (e (Sum.inl i)).rev.val<n
      rw [Fin.val_rev]
      omega
  omega

def weight (n : ℕ) (j : Fin (n+n)) : ℤ :=
  if j.val<n then -(j.val:ℤ) else (j.val:ℤ)

theorem paired_sum {n : ℕ} (e : Input n ≃ Fin (n+n))
    (ha : StrictMono (fun i => e (Sum.inl i)))
    (hb : StrictAnti (fun i => e (Sum.inr i))) :
    (∑ i : Fin n, |((e (Sum.inl i)).val:ℤ)-((e (Sum.inr i)).val:ℤ)|)=(n:ℤ)^2 := by
  have hterm (i : Fin n) :
      |((e (Sum.inl i)).val:ℤ)-((e (Sum.inr i)).val:ℤ)|=
        weight n (e (Sum.inl i))+weight n (e (Sum.inr i)) := by
    rcases one_each_half e ha hb i with ⟨hl,hr⟩|⟨hl,hr⟩
    · rw [abs_of_nonpos (by omega)]
      simp [weight,hl,not_lt.mpr hr]
      ring
    · rw [abs_of_nonneg (by omega)]
      simp [weight,hr,not_lt.mpr hl]
      ring
  calc
    _ = ∑ i : Fin n, (weight n (e (Sum.inl i))+weight n (e (Sum.inr i))) :=
      Finset.sum_congr rfl (fun i _ => hterm i)
    _ = ∑ j : Input n, weight n (e j) := by rw [Finset.sum_add_distrib,Fintype.sum_sum_type]
    _ = ∑ j : Fin (n+n), weight n j := Equiv.sum_comp e (weight n)
    _ = (n:ℤ)^2 := by
      rw [Fin.sum_univ_add]
      simp only [weight,Fin.coe_castAdd,Fin.coe_natAdd]
      have h1 (i : Fin n) : (if i.val<n then -(i.val:ℤ) else i.val) = -(i.val:ℤ) := by rw [if_pos i.isLt]
      have h2 (i : Fin n) : (if n+i.val<n then -((n+i.val:ℕ):ℤ) else ((n+i.val:ℕ):ℤ)) = (n:ℤ)+i.val := by
        rw [if_neg (by omega)]; push_cast; ring
      simp_rw [h1,h2,Finset.sum_neg_distrib,Finset.sum_add_distrib]
      simp
      ring
#print axioms low_impossible
#print axioms one_each_half
#print axioms paired_sum
end LeanMathProofs.Range0851_0900.N0884
