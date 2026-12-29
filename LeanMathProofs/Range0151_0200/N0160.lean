import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Crux 52(4), p162, MA369. The fourth term 1+3r of the arithmetic
progression equals the third plus fourth terms 2r²+2r³ of the geometric one. -/
namespace LeanMathProofs.Range0151_0200.N0160

theorem solution (r : ℝ) : 1+3*r=2*r^2+2*r^3 ↔
    r=1 ∨ r= -1+Real.sqrt 2/2 ∨ r= -1-Real.sqrt 2/2 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  constructor
  · intro h
    have hprod : (r-1)*(2*r^2+4*r+1)=0 := by nlinarith
    rcases mul_eq_zero.mp hprod with h1|h2
    · left; linarith
    · right
      have hprod2 : (2*(r+1)-Real.sqrt 2)*(2*(r+1)+Real.sqrt 2)=0 := by
        nlinarith
      rcases mul_eq_zero.mp hprod2 with hh|hh
      · left; linarith
      · right; linarith
  · rintro (rfl|rfl|rfl)
    · norm_num
    · have h3 := congrArg (fun x : ℝ => x*Real.sqrt 2) hs
      dsimp at h3
      nlinarith
    · have h3 := congrArg (fun x : ℝ => x*Real.sqrt 2) hs
      dsimp at h3
      nlinarith
end LeanMathProofs.Range0151_0200.N0160
#print axioms LeanMathProofs.Range0151_0200.N0160.solution
