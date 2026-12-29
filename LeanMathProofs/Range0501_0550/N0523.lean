import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

namespace LeanMathProofs.Range0501_0550.N0523

def squares (a b : ℕ) : Finset ℕ := (Finset.Icc a b).image (fun k => k^2)

theorem square_membership (a b n : ℕ) :
    n∈squares a b ↔ a^2≤n ∧ n≤b^2 ∧ ∃ k : ℕ, n=k^2 := by
  simp only [squares,Finset.mem_image,Finset.mem_Icc]
  constructor
  · rintro ⟨k,⟨h1,h2⟩,rfl⟩
    exact ⟨Nat.pow_le_pow_left h1 _,Nat.pow_le_pow_left h2 _,k,rfl⟩
  · rintro ⟨h1,h2,k,rfl⟩
    refine ⟨k,⟨?_,?_⟩,rfl⟩
    · by_contra! hc
      have hh := Nat.pow_lt_pow_left hc (by decide : (2:ℕ)≠0)
      omega
    · by_contra! hc
      have hh := Nat.pow_lt_pow_left hc (by decide : (2:ℕ)≠0)
      omega

theorem square_count (a b : ℕ) : (squares a b).card=b+1-a := by
  rw [squares,Finset.card_image_of_injective]
  · exact Nat.card_Icc _ _
  · intro x y h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · have hh := Nat.pow_lt_pow_left hlt (by decide : (2:ℕ)≠0)
      exact (ne_of_lt hh) h
    · have hh := Nat.pow_lt_pow_left hlt (by decide : (2:ℕ)≠0)
      exact (ne_of_gt hh) h

def solutionPairs : Finset (ℤ×ℤ) := {(99,100),(65,68),(51,60),(49,60),(35,68),(1,100)}

theorem classification (a b : ℤ) (ha : 0<a) (hab : a<b) :
    100*(b-a+1)=b^2-a^2+1 ↔ (a,b)∈solutionPairs := by
  constructor
  · intro h
    let d := b-a
    let e := b+a-100
    have hd : 0<d := by dsimp [d]; omega
    have hm : d*e=99 := by dsimp [d,e]; linear_combination -h
    have he : 1≤e := by
      by_contra! hn
      have hh := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hd) (show e≤0 by omega)
      omega
    have hle : d≤99 := by nlinarith
    have hD : d∣(99:ℤ) := ⟨e,hm.symm⟩
    have H : ∀ k : Fin 100, 0<k.val → k.val∣99 →
        k.val=1 ∨ k.val=3 ∨ k.val=9 ∨ k.val=11 ∨ k.val=33 ∨ k.val=99 := by decide +kernel
    let k : Fin 100 := ⟨d.toNat,by omega⟩
    have hk : (k.val:ℤ)=d := by dsimp [k]; omega
    have hkn : k.val∣99 := by
      have hdv : (k.val:ℤ)∣(99:ℤ) := by simpa only [hk] using hD
      exact_mod_cast hdv
    have hkpos : 0<k.val := by omega
    have hh := H k hkpos hkn
    have hcases : d=1 ∨ d=3 ∨ d=9 ∨ d=11 ∨ d=33 ∨ d=99 := by
      rcases hh with h|h|h|h|h|h <;> omega
    simp only [solutionPairs,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    rcases hcases with h1|h3|h9|h11|h33|h99 <;>
      first
      | rw [h1] at hm; dsimp [d,e] at h1 hm; omega
      | rw [h3] at hm; dsimp [d,e] at h3 hm; omega
      | rw [h9] at hm; dsimp [d,e] at h9 hm; omega
      | rw [h11] at hm; dsimp [d,e] at h11 hm; omega
      | rw [h33] at hm; dsimp [d,e] at h33 hm; omega
      | rw [h99] at hm; dsimp [d,e] at h99 hm; omega

  · intro h
    simp [solutionPairs] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

#print axioms square_membership
#print axioms square_count
#print axioms classification
end LeanMathProofs.Range0501_0550.N0523
