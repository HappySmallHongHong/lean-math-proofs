import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/-!
# CSMC 2022 A5
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2022/2022CSMC.pdf
Normalize PQ onto the x-axis with P=(0,0), Q=(L,0). From the diagram C
and D are between P,Q with CP=DQ=1, hence C=(1,0), D=(L-1,0), L>2.
A and B lie on the same side of PQ and their perpendicular feet are P,Q.
Let AP=a>0, hence A=(0,-a), B=(L,-2a). Their midpoint O=(L/2,-3a/2)
is the center of the circle with radius √19. AB=2√19 gives
L²+a²=76. C and D are symmetric about O's x-coordinate, so their radii
give (L/2-1)²+(3a/2)²=19. Thus all diagram length constraints are
represented; the second intersection R of line QB is not needed.
-/
namespace LeanMathProofs.Range0251_0300.N0273
def Config (a L : ℝ) : Prop :=
  0<a ∧ 2<L ∧ L^2+a^2=76 ∧ (L/2-1)^2+(3*a/2)^2=19

theorem length_AP (a L : ℝ) (h : Config a L) :
    a=Real.sqrt 15/2 ∧ L=17/2 := by
  rcases h with ⟨ha,hL,hdiam,hcircle⟩
  have hlin : L=1+2*a^2 := by nlinarith only [hdiam,hcircle]
  rw [hlin] at hdiam
  have hf : (a^2-15/4)*(a^2+5)=0 := by nlinarith only [hdiam]
  have ha2 : a^2=15/4 := by
    rcases mul_eq_zero.mp hf with hf | hf
    · linarith
    · nlinarith only [hf,sq_nonneg a]
  have hs : (Real.sqrt (15:ℝ))^2=15 := Real.sq_sqrt (by norm_num)
  have hsp : 0<Real.sqrt (15:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hfac : (a-Real.sqrt 15/2)*(a+Real.sqrt 15/2)=0 := by
    nlinarith only [ha2,hs]
  refine ⟨?_,by linarith⟩
  rcases mul_eq_zero.mp hfac with h | h <;> linarith
theorem attainable : Config (Real.sqrt 15/2) (17/2) := by
  have hs : (Real.sqrt (15:ℝ))^2=15 := Real.sq_sqrt (by norm_num)
  exact ⟨by positivity,by norm_num,by nlinarith only [hs],by nlinarith only [hs]⟩
#print axioms length_AP
#print axioms attainable
end LeanMathProofs.Range0251_0300.N0273
