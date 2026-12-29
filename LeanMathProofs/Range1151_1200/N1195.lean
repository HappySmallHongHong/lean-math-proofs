import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! Eliahou and Fromentin, Gapsets and numerical semigroups, JCTA 169
(2020) 105129, Lemma 3.5 and Proposition 3.7, author PDF pp.6–7,
https://arxiv.org/pdf/1811.10295#page=7.
Canonical partition of a nonempty gapset by multiplicity-width bands,
successive bands shifted into the preceding band, last band nonempty. -/
namespace LeanMathProofs.Range1151_1200.N1195
def Gapset (G : Finset ℕ) := (∀ x∈G, 0<x) ∧
  ∀ x y : ℕ, 0<x → 0<y → x+y∈G → x∈G ∨ y∈G
def Multiplicity (G : Finset ℕ) (m : ℕ) :=
  0<m ∧ m∉G ∧ ∀ n : ℕ, 0<n → n<m → n∈G
def Layer (G : Finset ℕ) (m i x : ℕ) :=
  x∈G ∧ i*m<x ∧ x<(i+1)*m

theorem multiple_not_gap (G : Finset ℕ) (m k : ℕ)
    (hg : Gapset G) (hm : Multiplicity G m) : k*m∉G := by
  induction k with
  | zero => simp only [zero_mul]; intro h; exact (Nat.lt_irrefl 0) (hg.1 0 h)
  | succ k ih =>
    intro h
    by_cases hk : k=0
    · subst k; exact hm.2.1 (by simpa using h)
    · rw [Nat.succ_mul] at h
      exact (hg.2 (k*m) m (Nat.mul_pos (Nat.pos_of_ne_zero hk) hm.1) hm.1 h).elim ih hm.2.1

theorem shifted_layer (G : Finset ℕ) (m i x : ℕ)
    (hg : Gapset G) (hm : Multiplicity G m) :
    Layer G m (i+1) x → Layer G m i (x-m) := by
  rintro ⟨hx,hlo,hhi⟩
  have H₁ : (i+1)*m=i*m+m := by ring
  have H₂ : (i+1+1)*m=(i+1)*m+m := by ring
  have hxm : 0<x-m := by omega
  have hsum : (x-m)+m=x := by omega
  have hg' : x-m∈G := (hg.2 (x-m) m hxm hm.1 (by simpa [hsum] using hx)).resolve_right hm.2.1
  exact ⟨hg',by omega,by omega⟩

theorem canonical_partition (G : Finset ℕ) (m c q f : ℕ)
    (hg : Gapset G) (hm : Multiplicity G m)
    (hf : f∈G) (hc : c=f+1) (hmax : ∀ x∈G, x≤f)
    (hq : 0<q) (hlo : (q-1)*m<c) (hhi : c≤q*m) :
    (∀ x : ℕ, x∈G ↔ ∃! i : ℕ, i<q ∧ Layer G m i x) ∧
    Layer G m (q-1) f ∧
    (∀ i x : ℕ, Layer G m (i+1) x → Layer G m i (x-m)) := by
  refine ⟨?_,?_,fun i x => shifted_layer G m i x hg hm⟩
  · intro x
    constructor
    · intro hx
      have hxlt : x<q*m := by have := hmax x hx; omega
      let i := x/m
      have hi : i<q := (Nat.div_lt_iff_lt_mul hm.1).2 hxlt
      have hd := Nat.mod_add_div x m
      have hrem : x%m≠0 := by
        intro E
        have Ex : x=i*m := by dsimp [i]; rw [E,zero_add] at hd; simpa [mul_comm] using hd.symm
        exact multiple_not_gap G m i hg hm (Ex ▸ hx)
      have hmain : x=i*m+x%m := by dsimp [i]; simpa [mul_comm,add_comm] using hd.symm
      have hnext : (i+1)*m=i*m+m := by ring
      have hmod := Nat.mod_lt x hm.1
      refine ⟨i,⟨hi,⟨hx,by omega,by omega⟩⟩,?_⟩
      intro j hj
      have hjle : j ≤ i := (Nat.le_div_iff_mul_le hm.1).2 (Nat.le_of_lt hj.2.2.1)
      have hji : i<j+1 := (Nat.div_lt_iff_lt_mul hm.1).2 hj.2.2.2
      omega
    · rintro ⟨i,hi,_⟩
      exact hi.2.1
  · refine ⟨hf,?_,?_⟩
    · have hle : (q-1)*m≤f := by omega
      by_contra H
      have E : f=(q-1)*m := by omega
      exact multiple_not_gap G m (q-1) hg hm (E ▸ hf)
    · rw [show q-1+1=q by omega]
      omega

#print axioms multiple_not_gap
#print axioms shifted_layer
#print axioms canonical_partition
end LeanMathProofs.Range1151_1200.N1195
