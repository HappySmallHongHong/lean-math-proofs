import Mathlib

open scoped BigOperators

noncomputable section

namespace LeanMathProofs.Range1401_1450.N1426

def kernel (l m u : ℝ) := (u+l-2*m)/(u-l)

 theorem bounded_and_affine_invariance (l m u a b : ℝ) (hl : l ≤ m) (hu : m ≤ u) (hlu : l < u) (ha : 0 < a) : -1 ≤ kernel l m u ∧ kernel l m u ≤ 1 ∧ kernel (a*l+b) (a*m+b) (a*u+b)=kernel l m u := by
  have hd := sub_pos.mpr hlu
  unfold kernel
  refine ⟨(le_div_iff₀ hd).2 (by linarith), (div_le_iff₀ hd).2 (by linarith),?_⟩
  rw [show a*u+b+(a*l+b)-2*(a*m+b)=a*(u+l-2*m) by ring]
  rw [show a*u+b-(a*l+b)=a*(u-l) by ring]
  exact mul_div_mul_left _ _ (ne_of_gt ha)

 theorem reflection (l m u : ℝ) (_h : l < u) : kernel (-u) (-m) (-l) = -kernel l m u := by
  unfold kernel
  rw [show -l - -u = u-l by ring]
  rw [← neg_div]
  congr 1
  ring

 theorem asymmetry_witness : kernel 0 1 4=1/2 ∧ kernel (-4) (-1) 0= -1/2 := by
  norm_num [kernel]

#print axioms bounded_and_affine_invariance
#print axioms reflection
#print axioms asymmetry_witness

end LeanMathProofs.Range1401_1450.N1426
