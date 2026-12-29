import Mathlib

open scoped BigOperators
namespace LeanMathProofs.Range1551_1600.N1551

-- Shao--Jahanbani, MATCH 97 (2027), theorem 1 corrected upper bound.
theorem drso_sombor_edge_upper (x y δ : ℝ) (hδ:0<δ) (hx:δ≤x) (hy:δ≤y) :
    Real.sqrt (x^4+y^4)/(x*y) ≤ Real.sqrt (x^2+y^2)/δ := by
  have hxp : 0<x := hδ.trans_le hx
  have hyp : 0<y := hδ.trans_le hy
  have pxy : 0<x*y := mul_pos hxp hyp
  apply (div_le_div_iff₀ pxy hδ).2
  have hs1 := Real.sq_sqrt (by positivity : 0≤x^4+y^4)
  have hs2 := Real.sq_sqrt (by positivity : 0≤x^2+y^2)
  apply (sq_le_sq₀ (by positivity) (by positivity)).1
  rw [mul_pow,mul_pow,hs1,hs2]
  have hdx : δ^2≤x^2 := by nlinarith
  have hdy : δ^2≤y^2 := by nlinarith
  have hm1 := mul_le_mul_of_nonneg_right hdy (sq_nonneg (x^2))
  have hm2 := mul_le_mul_of_nonneg_right hdx (sq_nonneg (y^2))
  nlinarith
theorem drso_sombor_upper {ι:Type*} (s:Finset ι) (x y:ι→ℝ) (δ:ℝ)
    (hd:0<δ) (hx:∀ i∈s,δ≤x i) (hy:∀ i∈s,δ≤y i) :
    (∑ i∈s,Real.sqrt ((x i)^4+(y i)^4)/(x i*y i)) ≤
      (1/δ)*(∑ i∈s,Real.sqrt ((x i)^2+(y i)^2)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  simpa [div_eq_mul_inv,mul_comm] using drso_sombor_edge_upper (x i) (y i) δ hd (hx i hi) (hy i hi)

#print axioms drso_sombor_edge_upper
#print axioms drso_sombor_upper

end LeanMathProofs.Range1551_1600.N1551
