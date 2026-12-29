import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
namespace LeanMathProofs.Range0201_0250.N0212
/-- British Mathematical Olympiad Round 1, 19 November 2025, Q2. -/
theorem bmo2025_r1_q2 (x y z : ℝ) :
    (x^2+2*y*z=4 ∧ y^2+2*z*x=4 ∧ z^2+2*x*y=1) ↔
    (x=2∧y=0∧z=1)∨(x=0∧y=2∧z=1)∨
    (x= -2∧y=0∧z= -1)∨(x=0∧y= -2∧z= -1) := by
  constructor
  · rintro ⟨hx,hy,hz⟩
    have hd : (x-y)*(x+y-2*z)=0 := by nlinarith
    have hne : x≠y := by
      intro h
      subst y
      nlinarith [sq_nonneg (x-z),sq_nonneg x]
    have hsum : x+y=2*z := by
      have h := (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr hne)
      linarith
    have hs : (x+y+z)^2=9 := by nlinarith
    have hzsq : z^2=1 := by
      have hh : x+y+z=3*z := by linarith
      rw [hh] at hs
      nlinarith
    have hzfact : (z-1)*(z+1)=0 := by nlinarith
    have hxy : x*y=0 := by linarith
    rcases mul_eq_zero.mp hzfact with hp|hp <;> rcases mul_eq_zero.mp hxy with hq|hq
    · exact Or.inr (Or.inl ⟨hq,by linarith,by linarith⟩)
    · exact Or.inl ⟨by linarith,hq,by linarith⟩
    · exact Or.inr (Or.inr (Or.inr ⟨hq,by linarith,by linarith⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨by linarith,hq,by linarith⟩))
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> norm_num
#print axioms bmo2025_r1_q2
end LeanMathProofs.Range0201_0250.N0212
