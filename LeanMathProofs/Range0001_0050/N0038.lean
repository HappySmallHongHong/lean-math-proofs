import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

/-! Crux Mathematicorum 5054: minimal binary weight of a positive multiple of 2025. -/
namespace LeanMathProofs.Range0001_0050.N0038
open Finset
open scoped BigOperators

private theorem pow_residue (k : ℕ) :
    2 ^ k % 15 = 1 ∨ 2 ^ k % 15 = 2 ∨ 2 ^ k % 15 = 4 ∨ 2 ^ k % 15 = 8 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h | h | h <;> rw [h] <;> decide

private theorem no_one (a : ℕ) : ¬ 15 ∣ 2 ^ a := by
  have h := pow_residue a
  omega

private theorem no_two (a b : ℕ) : ¬ 15 ∣ (2 ^ a + 2 ^ b) := by
  have ha := pow_residue a
  have hb := pow_residue b
  rw [Nat.dvd_iff_mod_eq_zero]
  rw [Nat.add_mod]
  omega

private theorem no_three (a b c : ℕ) : ¬ 15 ∣ (2 ^ a + 2 ^ b + 2 ^ c) := by
  have ha := pow_residue a
  have hb := pow_residue b
  have hc := pow_residue c
  rw [Nat.dvd_iff_mod_eq_zero]
  rw [Nat.add_mod (2 ^ a + 2 ^ b), Nat.add_mod (2 ^ a)]
  omega

theorem lower_bound (s : Finset ℕ) (hne : s.Nonempty)
    (hd : 2025 ∣ ∑ i ∈ s, 2 ^ i) : 4 ≤ s.card := by
  have hd15 : 15 ∣ ∑ i ∈ s, 2 ^ i := dvd_trans (by decide : 15 ∣ 2025) hd
  have hp := Finset.card_pos.mpr hne
  by_contra h
  have hc : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  rcases hc with hc | hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
    simp at hd15
    exact no_one a hd15
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
    simp [hab] at hd15
    exact no_two a b hd15
  · obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hc
    simp [hab,hac,hbc] at hd15
    exact no_three a b c (by simpa [Nat.add_assoc] using hd15)

theorem attained : ∃ s : Finset ℕ, s.card = 4 ∧ 2025 ∣ ∑ i ∈ s, 2 ^ i := by
  refine ⟨{0,14,15,17}, ?_, ?_⟩ <;> decide

end LeanMathProofs.Range0001_0050.N0038
#print axioms LeanMathProofs.Range0001_0050.N0038.lower_bound
#print axioms LeanMathProofs.Range0001_0050.N0038.attained
