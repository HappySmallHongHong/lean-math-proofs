import Mathlib.Tactic
namespace LeanMathProofs.Range1251_1300.N1266
variable {R : Type*} [Ring R]
/-- Saad–Zailaee, Mathematics 2026, 1837, Proposition 7; 
the zero idempotent is essential in the reverse direction. -/
theorem characterization :
    (∀ a b : R, a*b=0 → a=0 ∨ b=0) ↔
    (∀ a b : R, (a*b)*(a*b)=a*b → a*b*a=a ∨ b*a*b=b) := by
  constructor
  · intro h a b hi
    have hzero : (a*b)*(1-a*b)=0 := by
      rw [mul_sub,mul_one,hi,sub_self]
    rcases h _ _ hzero with hz|hz
    · rcases h a b hz with rfl|rfl
      · left; simp
      · right; simp
    · left
      have hh : a*b=1 := (sub_eq_zero.mp hz).symm
      rw [hh,one_mul]
  · intro h a b hz
    have hi : (a*b)*(a*b)=a*b := by simp [hz]
    rcases h a b hi with ha|hb
    · left; simpa [hz] using ha.symm
    · right
      have he : b*a*b=b*(a*b) := mul_assoc _ _ _
      rw [he,hz,mul_zero] at hb
      exact hb.symm
#print axioms characterization
end LeanMathProofs.Range1251_1300.N1266
