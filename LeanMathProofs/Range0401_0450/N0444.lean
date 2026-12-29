import Mathlib.Tactic
namespace LeanMathProofs.Range0401_0450.N0444
-- The exhibited positive constant is 10; classify every positive integer solution.
theorem solution :
    ∃ c : ℤ, 0<c ∧ ∀ x y : ℤ, 0<x → 0<y →
      (x*y^2-y^2-x+y=c ↔
      (x=1∧y=11)∨(x=2∧y=3)∨(x=4∧y=2)) := by
  refine ⟨10,by decide,?_⟩
  intro x y hx hy
  constructor
  · intro h
    have hprod : (y-1)*(x*(y+1)-y)=10 := by nlinarith only [h]
    have hy2 : 2≤y := by
      by_contra hh
      have he : y=1 := by omega
      rw [he] at hprod
      norm_num at hprod
    have hq : 1≤x*(y+1)-y := by
      have hmul:=mul_le_mul_of_nonneg_right (show 1≤x by omega) (show 0≤y+1 by omega)
      nlinarith only [hmul]
    have hy11 : y≤11 := by
      have hh := mul_le_mul_of_nonneg_left hq (show 0≤y-1 by omega)
      nlinarith only [hh,hprod]
    interval_cases y <;> norm_num at hprod ⊢ <;> omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num
#print axioms solution
end LeanMathProofs.Range0401_0450.N0444
