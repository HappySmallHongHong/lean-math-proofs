import Mathlib

namespace LeanMathProofs.Range1451_1500.N1486

-- Orthogonal right triangles. PR is hypotenuse of PSR; PQ of PRQ.
theorem right_triangles (pr rq : ℝ) (hpr : 0<pr) (hrq : 0<rq)
    (h1 : pr^2=12^2+9^2) (h2 : 25^2=pr^2+rq^2) :
    pr=15 ∧ rq=20 ∧ (12*9+pr*rq)/2=204 := by
  have ha : (pr-15)*(pr+15)=0 := by nlinarith
  have hp : pr=15 := by rcases mul_eq_zero.mp ha with ha|ha <;> linarith
  rw [hp] at h2
  have hb : (rq-20)*(rq+20)=0 := by nlinarith
  have hq : rq=20 := by rcases mul_eq_zero.mp hb with hb|hb <;> linarith
  exact ⟨hp,hq,by rw [hp,hq]; norm_num⟩
-- S=(0,0), R=(9,0), P=(0,12), Q=(x,y) is on opposite side of PR from S.
theorem diagonal (x y : ℝ) (hx : 9<x)
    (hperp : -9*(x-9)+12*y=0)
    (hRQ : (x-9)^2+y^2=400) :
    x=25 ∧ y=12 ∧ x^2+y^2=769 := by
  have h0 : (x-25)*(x+7)=0 := by
    nlinarith [congrArg (fun z : ℝ => z^2) hperp]
  have hx' : x=25 := by rcases mul_eq_zero.mp h0 with h0|h0 <;> linarith
  have hy : y=12 := by linarith
  exact ⟨hx',hy,by rw [hx',hy]; norm_num⟩

-- Cosines of both requested acute angles are the adjacent-side to
-- hypotenuse ratios in their respective right triangles.
theorem equal_angles (pr : ℝ) (hpr : pr=15) :
    Real.arccos (pr/25)=Real.arccos (9/pr) := by
  rw [hpr]
  congr 1
  norm_num

theorem diagonal_length (x y : ℝ) (hx : 9<x)
    (hperp : -9*(x-9)+12*y=0) (hRQ : (x-9)^2+y^2=400) :
    Real.sqrt (x^2+y^2)=Real.sqrt 769 := by
  obtain ⟨_,_,h⟩ := diagonal x y hx hperp hRQ
  rw [h]

#print axioms equal_angles
#print axioms diagonal_length
#print axioms right_triangles
#print axioms diagonal

end LeanMathProofs.Range1451_1500.N1486
