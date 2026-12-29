import Mathlib.Tactic
namespace LeanMathProofs.Range0551_0600.N0569
/-- False and true stand for A and B. Position zero represents the first term. -/
def Valid (x : ℕ → Bool) (m n : ℕ) : Prop :=
  ∀ i, (x i = false → x (i+m) = true) ∧
       (x i = true → x (i+n) = false)
theorem no_one_two : ¬ ∃ x, Valid x 1 2 := by
  rintro ⟨x,h⟩
  have hA : ∀ i, x i = false → False := by
    intro i hi
    have h1 := (h i).1 hi
    have h3 := (h (i+1)).2 h1
    have h2 : x (i+2) = true := by
      cases he : x (i+2)
      · have h3' := (h (i+2)).1 he
        simp [show i+2+1=i+1+2 by omega,h3] at h3'
      · rfl
    have h4 := (h (i+2)).2 h2
    have h4' := (h (i+1+2)).1 h3
    rw [show i+1+2+1=i+2+2 by omega,h4] at h4'
    contradiction
  cases h0 : x 0
  · exact hA 0 h0
  · exact hA 2 ((h 0).2 h0)
theorem dilation (m n r : ℕ) (hr : 0 < r) :
    (∃ x, Valid x m n) → ∃ y, Valid y (r*m) (r*n) := by
  rintro ⟨x,h⟩
  refine ⟨fun i => x (i/r), ?_⟩
  intro i
  have h1 : (i+r*m)/r=i/r+m := by rw [Nat.mul_comm r m, Nat.add_mul_div_right _ _ hr]
  have h2 : (i+r*n)/r=i/r+n := by rw [Nat.mul_comm r n, Nat.add_mul_div_right _ _ hr]
  simpa only [h1,h2] using h (i/r)
#print axioms no_one_two
#print axioms dilation
end LeanMathProofs.Range0551_0600.N0569
