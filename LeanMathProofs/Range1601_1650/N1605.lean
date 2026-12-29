import Mathlib

namespace LeanMathProofs.Range1601_1650.N1605

/- Bateman et al., EJGTA14(2) (2026), Lemma 3.1 and its proof.
The eigenvalue-one kernel equations of the stated directed Dutch windmill
block matrix: root row, path-successor rows and terminal rows. Pure matrix
algebra, no consensus system application. -/

open Finset

def kernelEquations (eta kappa : ℕ) (r : ℝ) (p : Fin eta → ℕ → ℝ) : Prop :=
  ((eta : ℝ) - 1) * r - ∑ m : Fin eta, p m 0 = 0 ∧
  (∀ m : Fin eta, ∀ j, j + 1 < kappa → -p m (j+1) = 0) ∧
  (∀ _m : Fin eta, -r = 0)

theorem kernel_characterization {eta kappa : ℕ} (he : 0 < eta)
    (r : ℝ) (p : Fin eta → ℕ → ℝ) :
    kernelEquations eta kappa r p ↔
      r = 0 ∧ (∑ m : Fin eta, p m 0) = 0 ∧
      (∀ m : Fin eta, ∀ j, 0 < j → j < kappa → p m j = 0) := by
  constructor
  · rintro ⟨hrow, htail, hlast⟩
    have hr : r = 0 := by have h := hlast ⟨0, he⟩; linarith
    refine ⟨hr, ?_, ?_⟩
    · rw [hr] at hrow
      linarith
    · intro m j hj hk
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have h := htail m i hk
      linarith
  · rintro ⟨hr, hsum, htail⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hr, hsum]; ring
    · intro m j hj
      rw [htail m (j+1) (by omega) hj]; ring
    · intro m
      rw [hr]; ring

theorem construct_kernel {eta kappa : ℕ} (he : 0 < eta) (v : Fin eta → ℝ)
    (hv : ∑ m : Fin eta, v m = 0) :
    kernelEquations eta kappa 0 (fun m j => if j = 0 then v m else 0) := by
  rw [kernel_characterization he]
  refine ⟨rfl, ?_, ?_⟩
  · simpa using hv
  · intro m j hj hk
    simp [show j ≠ 0 by omega]

#print axioms kernel_characterization
#print axioms construct_kernel
end LeanMathProofs.Range1601_1650.N1605
