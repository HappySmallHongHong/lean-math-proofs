import Mathlib.Tactic
namespace LeanMathProofs.Range0351_0400.N0393
theorem solution (x y z : ℤ) :
    (x^2+y^2+z^2=2*(y*z+1) ∧ x+y+z=4018) ↔
    (x=1∧y=2009∧z=2008)∨(x=1∧y=2008∧z=2009)∨
    (x= -1∧y=2010∧z=2009)∨(x= -1∧y=2009∧z=2010) := by
  constructor
  · rintro ⟨h,hs⟩
    have hsum : x^2+(y-z)^2=2 := by nlinarith
    have hx : -1≤x ∧ x≤1 := by
      constructor <;> by_contra hh
      · have hh1 := mul_nonneg (show 0≤ -x-2 by omega) (show 0≤ -x+2 by omega)
        nlinarith [sq_nonneg (y-z)]
      · have hh1 := mul_nonneg (show 0≤x-2 by omega) (show 0≤x+2 by omega)
        nlinarith [sq_nonneg (y-z)]
    let d := y-z
    have hd : d^2+x^2=2 := by dsimp [d]; nlinarith
    have hds : -1≤d ∧ d≤1 := by
      constructor <;> by_contra hh
      · have hh1 := mul_nonneg (show 0≤ -d-2 by omega) (show 0≤ -d+2 by omega)
        nlinarith [sq_nonneg x]
      · have hh1 := mul_nonneg (show 0≤d-2 by omega) (show 0≤d+2 by omega)
        nlinarith [sq_nonneg x]
    have he : d=y-z := rfl
    obtain ⟨hx1,hx2⟩:=hx
    obtain ⟨hd1,hd2⟩:=hds
    interval_cases x <;> interval_cases d <;> norm_num at hd <;> omega
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> norm_num
#print axioms solution
end LeanMathProofs.Range0351_0400.N0393
