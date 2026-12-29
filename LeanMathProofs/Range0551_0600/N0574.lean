import Mathlib.Tactic
namespace LeanMathProofs.Range0551_0600.N0574
theorem solution :
    ¬∃ g : ℕ→ℕ, g 1=2 ∧ ∀ m n, 0<m→0<n→g (g n+m)=n+g m := by
  rintro ⟨g,h0,h⟩
  have h3 := h 1 1 (by decide) (by decide)
  rw [h0] at h3
  norm_num at h3
  have h4 := h 1 3 (by decide) (by decide)
  rw [h0,h3] at h4
  norm_num at h4
  have h5 := h 3 1 (by decide) (by decide)
  rw [h3,h0] at h5
  norm_num at h5
  have h7a := h 5 1 (by decide) (by decide)
  rw [h0,h5] at h7a
  norm_num at h7a
  have h7b := h 4 3 (by decide) (by decide)
  rw [h3,h4] at h7b
  norm_num at h7b
  omega
#print axioms solution
end LeanMathProofs.Range0551_0600.N0574
