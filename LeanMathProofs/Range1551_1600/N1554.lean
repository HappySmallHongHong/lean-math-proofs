import Mathlib

open scoped BigOperators
namespace LeanMathProofs.Range1551_1600.N1554

-- Shao--Jahanbani, MATCH 97 (2027), theorem 4 lower bound.
theorem drso_diminished_edge_lower (x y : ℝ) (hx:0<x) (hy:0<y) :
    2*(Real.sqrt (x^2+y^2)/(x+y)) ≤ Real.sqrt (x^4+y^4)/(x*y) := by
  have hp:0<x+y := by linarith
  have hp':0<x*y := by positivity
  rw [←mul_div_assoc]
  apply (div_le_div_iff₀ hp hp').2
  have hs1 := Real.sq_sqrt (by positivity : 0≤x^4+y^4)
  have hs2 := Real.sq_sqrt (by positivity : 0≤x^2+y^2)
  apply (sq_le_sq₀ (by positivity) (by positivity)).1
  simp only [mul_pow,hs1,hs2]
  have h1 : (x^2+y^2)^2 ≤ 2*(x^4+y^4) := by nlinarith [sq_nonneg (x^2-y^2)]
  have h2 : 4*x*y ≤ (x+y)^2 := by nlinarith [sq_nonneg (x-y)]
  have h3 : 2*x*y ≤ x^2+y^2 := by nlinarith [sq_nonneg (x-y)]
  have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0≤x^2+y^2)
  have h5 : x*y*(x^2+y^2) ≤ x^4+y^4 := by nlinarith
  have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg (x+y))
  have h7 := mul_le_mul_of_nonneg_left h2 (by positivity : 0≤x*y*(x^2+y^2))
  nlinarith
theorem drso_diminished_lower {ι:Type*} (s:Finset ι) (x y:ι→ℝ)
    (hx:∀ i∈s,0<x i) (hy:∀ i∈s,0<y i) :
    2*(∑ i∈s,Real.sqrt ((x i)^2+(y i)^2)/(x i+y i)) ≤
      (∑ i∈s,Real.sqrt ((x i)^4+(y i)^4)/(x i*y i)) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => drso_diminished_edge_lower (x i) (y i) (hx i hi) (hy i hi)

#print axioms drso_diminished_edge_lower
#print axioms drso_diminished_lower

end LeanMathProofs.Range1551_1600.N1554
