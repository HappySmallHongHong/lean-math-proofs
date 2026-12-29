import Mathlib

open scoped BigOperators

noncomputable section

namespace LeanMathProofs.Range1401_1450.N1403

def transform (x y z : ℝ) := x-(y-x)^2/(z-2*y+x)

 theorem geometric_exact (L a r : ℝ) (ha : a≠0) (hr : r≠1) : transform (L+a) (L+a*r) (L+a*r^2)=L := by
  have hd : L+a*r^2-2*(L+a*r)+(L+a) ≠ 0 := by
    have h : L+a*r^2-2*(L+a*r)+(L+a) = a*(r-1)^2 := by ring
    rw [h]
    exact mul_ne_zero ha (pow_ne_zero _ (sub_ne_zero.mpr hr))
  unfold transform
  field_simp [hd]
  ring

 theorem non_geometric_contrast : transform 1 2 4=0 ∧ transform 1 2 5=1/2 := by
  norm_num [transform]

#print axioms geometric_exact
#print axioms non_geometric_contrast

end LeanMathProofs.Range1401_1450.N1403
