import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

namespace LeanMathProofs.Range0051_0100.N0074

private theorem two_dvd_mul_int (x y : ℤ) (h : (2:ℤ) ∣ x*y) :
    (2:ℤ) ∣ x ∨ (2:ℤ) ∣ y := by
  rw [Int.dvd_iff_emod_eq_zero] at h ⊢
  by_contra! h'
  have hx : x%2=1 := by omega
  have hy : y%2=1 := by omega
  rw [Int.mul_emod,hx,hy] at h
  norm_num at h

/-- Swiss MO Second Round 2024 N2. Positive n and possibly negative integer divisors.
Source: https://imosuisse.github.io/files/exams/second-round-2024-english.pdf -/
theorem swissMO2024_n2 (n : ℤ) (_hn : 0<n) :
    (∀ x : ℤ, x ∣ n → ∃ y : ℤ, y ∣ n ∧ (x+y) ∣ n) ↔ (2:ℤ) ∣ n := by
  constructor
  · intro h
    by_contra hnodd
    have hmod : n%2=1 := by rw [Int.dvd_iff_emod_eq_zero] at hnodd; omega
    obtain ⟨y,hy,hs⟩ := h n (dvd_refl n)
    have hyodd : y%2=1 := by
      have hny : ¬ (2:ℤ) ∣ y := fun h2 => hnodd (dvd_trans h2 hy)
      rw [Int.dvd_iff_emod_eq_zero] at hny
      omega
    have h2 : (2:ℤ) ∣ n+y := by
      rw [Int.dvd_iff_emod_eq_zero,Int.add_emod,hmod,hyodd]
      norm_num
    exact hnodd (dvd_trans h2 hs)
  · intro h x hx
    obtain ⟨k,hk⟩ := hx
    have h' : (2:ℤ) ∣ x*k := by rwa [← hk]
    rcases two_dvd_mul_int x k h' with hxe | hke
    · obtain ⟨t,ht⟩ := hxe
      refine ⟨-t,⟨-2*k,?_⟩,⟨2*k,?_⟩⟩ <;> rw [hk,ht] <;> ring
    · obtain ⟨t,ht⟩ := hke
      exact ⟨x,⟨k,hk⟩,⟨t,by rw [hk,ht]; ring⟩⟩

#print axioms swissMO2024_n2
end LeanMathProofs.Range0051_0100.N0074
