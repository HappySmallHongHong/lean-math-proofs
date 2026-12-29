import Mathlib.Tactic
import Mathlib.Data.Real.Sqrt
namespace LeanMathProofs.Range1151_1200.N1199
/-- Coordinates after horizontal translation: Q=(-x,1), S=(x,1),
R=(0,r), P=(0,1+y). All three required pair distances use radii sums. -/
theorem radius (r x y : ℝ) (hr : 0<r) (_hy : 0<y)
    (hQR : x^2+(1-r)^2=(1+r)^2)
    (hQP : x^2+y^2=4) (hPR : 1+y-r=1+r) :
    r=(Real.sqrt 5-1)/2 := by
  have hsq : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  have hs : 0≤Real.sqrt 5 := Real.sqrt_nonneg _
  have hy' : y=2*r := by linarith
  have h : r^2+r=1 := by nlinarith [hQR,hQP,congrArg (fun t : ℝ => t^2) hy']
  have hf : (2*r+1-Real.sqrt 5)*(2*r+1+Real.sqrt 5)=0 := by nlinarith
  rcases mul_eq_zero.mp hf with hf|hf <;> linarith
theorem feasible : ∃ r x y : ℝ, 0<r ∧ r<1 ∧ 1<x ∧ 0<y ∧
    x^2+(1-r)^2=(1+r)^2 ∧ x^2+y^2=4 ∧ 1+y-r=1+r := by
  let r : ℝ := (Real.sqrt 5-1)/2
  have hs : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  have hn : 0≤Real.sqrt 5 := Real.sqrt_nonneg _
  have hr : 0<r := by dsimp [r]; nlinarith
  have hrl : r<1 := by dsimp [r]; nlinarith
  have hrq : r^2+r=1 := by dsimp [r]; nlinarith
  have hx := Real.sq_sqrt (show 0≤4*r by positivity)
  have hnx : 0≤Real.sqrt (4*r) := Real.sqrt_nonneg _
  have hrlow : 1/4<r := by dsimp [r]; nlinarith
  have hxlow : 1<Real.sqrt (4*r) := by nlinarith
  refine ⟨r,Real.sqrt (4*r),2*r,hr,hrl,hxlow,by positivity,?_,?_,by ring⟩
  · nlinarith
  · nlinarith
#print axioms radius
#print axioms feasible
end LeanMathProofs.Range1151_1200.N1199
