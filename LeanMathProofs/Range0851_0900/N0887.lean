import Mathlib.Data.Real.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0851_0900.N0887
/-- The polynomial identity forces common roots to equal 1 in any field. -/
theorem common_root {K : Type*} [Field K] (t x : K) :
    x^4+t*x^2+1=0 ∧ x^3+t*x+1=0 ↔ t= -2 ∧ x=1 := by
  constructor
  · rintro ⟨h1,h2⟩
    have h : 1-x=0 := by linear_combination h1-x*h2
    have hx : x=1 := by exact (sub_eq_zero.mp h).symm
    subst x
    norm_num at h2 ⊢
    linear_combination h2
  · rintro ⟨rfl,rfl⟩
    norm_num

theorem parameter (t : ℝ) :
    (∃ x : ℝ, x^4+t*x^2+1=0 ∧ x^3+t*x+1=0) ↔ t= -2 := by
  constructor
  · rintro ⟨x,h⟩
    exact ((common_root t x).mp h).1
  · intro h
    exact ⟨1,(common_root t 1).mpr ⟨h,rfl⟩⟩
#print axioms common_root
#print axioms parameter
end LeanMathProofs.Range0851_0900.N0887
