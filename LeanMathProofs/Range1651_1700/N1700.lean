import Mathlib
namespace LeanMathProofs.Range1651_1700.N1700
/- Harrell–Davis (1982), weights from beta CDF increments;
given monotone finite CDF grid with endpoints zero/one, exact
normalization, order bounds and affine equivariance. -/
open Finset
def weight (B : ℕ → ℝ) (i : ℕ) : ℝ := B (i+1)-B i
noncomputable def hdEstimate (B x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, weight B i*x i

theorem total_weight (B : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, weight B i = B n-B 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    unfold weight
    ring

theorem estimate_bounds (B x : ℕ → ℝ) (n : ℕ) (lo hi : ℝ)
    (h0 : B 0=0) (hn : B n=1) (hB : ∀ i<n, B i≤B (i+1))
    (hx : ∀ i<n, lo≤x i ∧ x i≤hi) :
    lo≤hdEstimate B x n ∧ hdEstimate B x n≤hi := by
  have htotal : ∑ i ∈ range n, weight B i=1 := by rw [total_weight,h0,hn];norm_num
  have hnw : ∀ i ∈ range n, 0≤weight B i := fun i hi => sub_nonneg.mpr (hB i (mem_range.mp hi))
  unfold hdEstimate
  constructor
  · calc
      lo = (∑ i ∈ range n, weight B i)*lo := by rw [htotal,one_mul]
      _ = ∑ i ∈ range n, weight B i*lo := by rw [sum_mul]
      _ ≤ ∑ i ∈ range n, weight B i*x i :=
        sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hx i (mem_range.mp hi)).1 (hnw i hi))
  · calc
      ∑ i ∈ range n, weight B i*x i ≤ ∑ i ∈ range n, weight B i*hi :=
        sum_le_sum (fun i hi' => mul_le_mul_of_nonneg_left (hx i (mem_range.mp hi')).2 (hnw i hi'))
      _ = hi := by rw [← sum_mul,htotal,one_mul]

theorem estimate_affine (B x : ℕ → ℝ) (n : ℕ) (a b : ℝ)
    (h0 : B 0=0) (hn : B n=1) :
    hdEstimate B (fun i => a*x i+b) n=a*hdEstimate B x n+b := by
  have htotal : ∑ i ∈ range n,weight B i=1 := by rw [total_weight,h0,hn];norm_num
  unfold hdEstimate
  calc
    ∑ i ∈ range n,weight B i*(a*x i+b) =
        (∑ i ∈ range n,a*(weight B i*x i))+(∑ i ∈ range n,weight B i*b) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        ring
    _ = a*(∑ i ∈ range n,weight B i*x i)+b := by
      rw [← mul_sum,← sum_mul,htotal,one_mul]

#print axioms total_weight
#print axioms estimate_bounds
#print axioms estimate_affine
end LeanMathProofs.Range1651_1700.N1700
