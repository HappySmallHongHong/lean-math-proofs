import Mathlib
namespace LeanMathProofs.Range1501_1550.N1513
open scoped BigOperators
variable {V E : Type*} [Fintype V] [Fintype E]
noncomputable def hamming (b : V → E → Bool) (i j : V) : ℝ :=
  ∑ e, if b i e = b j e then 0 else 1
noncomputable def bit (b : V → E → Bool) (i : V) (e : E) : ℝ := if b i e then 1 else 0
omit [Fintype V] [Fintype E] in
theorem bit_diff (b : V → E → Bool) (i j : V) (e : E) :
    (if b i e = b j e then (0:ℝ) else 1) = (bit b i e-bit b j e)^2 := by
  unfold bit
  cases h : b i e <;> cases h' : b j e <;> norm_num [h,h']
theorem sum_kernel (x y : V → ℝ) (h : ∑ i,y i=0) :
    (∑ i,∑ j,(x i-x j)^2*y i*y j) = -2*(∑ i,x i*y i)^2 := by
  calc
    _ = ∑ i,∑ j, ((x i)^2*y i*y j + y i*((x j)^2*y j) - 2*(x i*y i)*(x j*y j)) := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring
    _ = _ := by
      simp_rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
      rw [h]
      simp
      simp_rw [mul_comm (y _) (∑ i, x i ^ 2 * y i), ← Finset.mul_sum]
      rw [h]
      simp
      have he : (∑ j, 2*(x j*y j)*(∑ i,x i*y i)) = 2*(∑ i,x i*y i)^2 := by
        rw [show (∑ j,2*(x j*y j)*(∑ i,x i*y i)) =
          ∑ j, (2*(∑ i,x i*y i))*(x j*y j) by
            apply Finset.sum_congr rfl; intro j _;ring, ← Finset.mul_sum]
        ring
      rw [he]
theorem conditional_negative_identity (b : V → E → Bool) (y : V → ℝ) (h : ∑ i,y i=0) :
    (∑ i,∑ j,hamming b i j*y i*y j) =
      ∑ e, -2*(∑ i,bit b i e*y i)^2 := by
  unfold hamming
  simp_rw [bit_diff,Finset.sum_mul]
  calc
    (∑ i,∑ j,∑ e, (bit b i e-bit b j e)^2*y i*y j) =
        ∑ e,∑ i,∑ j,(bit b i e-bit b j e)^2*y i*y j := by
      conv_lhs =>
        arg 2
        ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      exact sum_kernel (fun i=>bit b i e) y h
theorem conditional_negative (b : V → E → Bool) (y : V → ℝ) (h : ∑ i,y i=0) :
    (∑ i,∑ j,hamming b i j*y i*y j) ≤ 0 := by
  rw [conditional_negative_identity b y h]
  exact Finset.sum_nonpos fun e _ => by nlinarith [sq_nonneg (∑ i,bit b i e * y i)]
#print axioms conditional_negative_identity
#print axioms conditional_negative
#print axioms bit_diff
#print axioms sum_kernel
end LeanMathProofs.Range1501_1550.N1513
