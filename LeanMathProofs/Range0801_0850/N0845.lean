import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Find
/-! Woeginger, An axiomatic characterization of the Hirsch-index,
Math. Social Sci.56(2)224–232 (2008), Definition2.1 and Theorem4.1,
https://sci2s.ugr.es/sites/default/files/files/TematicWebSites/hindex/Woeginger2008.pdf#page=5
Unsorted citation lists modulo permutation, zero and dominance conditions.
We use the exact weaker D0 explicitly permitted in the paragraph after
Theorem4.1, plus A1 and B. The model realizes the Hirsch count threshold.
We prove a global length bound, stable extension at the current index,
and exact index of a sufficiently cited finite rectangular publication
record. No claim of the full source characterization is necessary here.
-/
namespace LeanMathProofs.Range0801_0850.N0845
structure Index where
  f : List ℕ → ℕ
  zero : ∀ l, (∀ a ∈ l, a=0) → f l=0
  perm : ∀ l m, l.Perm m → f l=f m
  monoInsert : ∀ a l, f l ≤ f (a::l)
  monoCoord : ∀ l m, List.Forall₂ (·≤·) l m → f l≤f m
  A1 : ∀ a l, a≤f l → f (a::l)=f l
  B : ∀ a b l, a≤b → f (b::l)≤f (a::l)+1
  D0 : ∀ k, f (List.replicate k k)=k

def countGE (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::l => (if k≤a then 1 else 0)+countGE k l

theorem countLength (k : ℕ) (l : List ℕ) : countGE k l≤l.length := by
  induction l with
  | nil => simp [countGE]
  | cons a l ih =>
    simp only [countGE,List.length_cons]; split <;> omega

theorem countAnti (k j : ℕ) (l : List ℕ) (h : k≤j) : countGE j l≤countGE k l := by
  induction l with
  | nil => simp [countGE]
  | cons a l ih =>
    simp only [countGE]
    by_cases hj : j≤a
    · simp [hj,le_trans h hj]; exact ih
    · simp [hj]; split <;> omega

theorem countPerm (k : ℕ) {l m : List ℕ} (h : l.Perm m) : countGE k l=countGE k m := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [countGE,ih]
  | swap a b l => simp [countGE]; omega
  | trans h1 h2 i1 i2 => exact i1.trans i2

theorem countCoord (k : ℕ) {l m : List ℕ} (h : List.Forall₂ (·≤·) l m) :
    countGE k l ≤ countGE k m := by
  induction h with
  | nil => rfl
  | @cons a b l m hab hl ih =>
    simp only [countGE]
    by_cases hk : k≤a
    · simp [hk,le_trans hk hab,ih]
    · simp [hk]; split <;> omega

theorem fails (l : List ℕ) : ∃ k, countGE k l<k :=
  ⟨l.length+1,by have := countLength (l.length+1) l; omega⟩

def h (l : List ℕ) : ℕ := Nat.find (fails l)-1

theorem threshold (l : List ℕ) (k : ℕ) : k≤h l ↔ k≤countGE k l := by
  have H := Nat.find_spec (fails l)
  have hp : 0 < Nat.find (fails l) := by omega
  unfold h
  constructor
  · intro hk
    have hm : k < Nat.find (fails l) := by omega
    have := Nat.find_min (fails l) hm
    omega
  · intro hk
    by_contra! hh
    have he : Nat.find (fails l)≤k := by omega
    have HA := countAnti _ _ l he
    omega

theorem hGood (l : List ℕ) : h l ≤ countGE (h l) l := (threshold _ _).mp le_rfl
theorem hBad (l : List ℕ) : countGE (h l+1) l≤h l := by
  have H : ¬ h l+1≤countGE (h l+1) l := fun h' => (Nat.not_succ_le_self _) ((threshold _ _).mpr h')
  omega

theorem countRep (n a k : ℕ) (hka : k≤a) : countGE k (List.replicate n a)=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,countGE,hka,ih,Nat.succ_eq_add_one,Nat.add_comm]

theorem lengthBound (I : Index) (l : List ℕ) : I.f l≤l.length := by
  induction l with
  | nil => rw [I.zero [] (by simp)]; simp
  | cons a l ih =>
    have h0 := I.A1 0 l (Nat.zero_le _)
    have h1 := I.B 0 a l (Nat.zero_le _)
    rw [h0] at h1
    simp only [List.length_cons]
    omega

theorem highRectangle (I : Index) (k : ℕ) (l : List ℕ) (hl : l.length=k)
    (hc : ∀ a ∈ l, k≤a) : I.f l=k := by
  have lower (l' : List ℕ) (hh : ∀ a ∈ l', k≤a) :
      List.Forall₂ (·≤·) (List.replicate l'.length k) l' := by
    induction l' with
    | nil => exact List.Forall₂.nil
    | cons a tl ih =>
      apply List.Forall₂.cons
      · exact hh a (by simp)
      · exact ih (fun b hb => hh b (by simp [hb]))
  have hL := lower l hc
  rw [hl] at hL
  have h1 := I.monoCoord _ _ hL
  rw [I.D0] at h1
  have h2 := lengthBound I l
  omega

theorem extensionStable (I : Index) (l m : List ℕ) (hm : ∀ a ∈ m,a≤I.f l) :
    I.f (m++l)=I.f l := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    have h := ih (fun a ha => hm a (by simp [ha]))
    change I.f (a::(m++l))=I.f l
    rw [I.A1 a (m++l) (by rw [h]; exact hm a (by simp)),h]

def model : Index where
  f := h
  zero := by
    intro l hz
    have hc : countGE 1 l=0 := by
      induction l with
      | nil => rfl
      | cons a t ih =>
        have ha := hz a (by simp)
        simp [countGE,ha,ih (fun b hb => hz b (by simp [hb]))]
    by_contra! hh
    have h1 := (threshold l 1).mp (by omega)
    omega
  perm := by
    intro l m hp
    apply le_antisymm
    · apply (threshold _ _).mpr; rw [← countPerm (h l) hp]; exact hGood l
    · apply (threshold _ _).mpr; rw [countPerm (h m) hp]; exact hGood m
  monoInsert := by
    intro a l
    apply (threshold _ _).mpr
    have hh := hGood l
    simp only [countGE]; split <;> omega
  monoCoord := by
    intro l m hl
    exact (threshold _ _).mpr (le_trans (hGood l) (countCoord (h l) hl))
  A1 := by
    intro a l ha
    apply le_antisymm
    · by_contra! hh
      have h1 : h l+1≤h (a::l) := by omega
      have h2 := (threshold _ _).mp h1
      simp [countGE,show ¬ h l+1≤a by omega] at h2
      have hb := hBad l
      omega
    · apply (threshold _ _).mpr
      have hh := hGood l
      simp only [countGE]; split <;> omega
  B := by
    intro a b l hab
    by_contra! hh
    have H : h (a::l)+2≤h (b::l) := by omega
    have H' := (threshold _ _).mp H
    have hb := hBad (a::l)
    have hm := countAnti (h (a::l)+1) (h (a::l)+2) l (by omega)
    simp only [countGE] at H' hb
    split at H' <;> split at hb <;> omega
  D0 := by
    intro k
    apply le_antisymm
    · have ht := hGood (List.replicate k k)
      have hh := countLength (h (List.replicate k k)) (List.replicate k k)
      simp at hh
      omega
    · apply (threshold _ _).mpr
      rw [countRep _ _ _ le_rfl]

theorem concrete : model.f [5,4,3,2,1]=3 := by decide
#print axioms threshold
#print axioms lengthBound
#print axioms highRectangle
#print axioms extensionStable
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0801_0850.N0845
