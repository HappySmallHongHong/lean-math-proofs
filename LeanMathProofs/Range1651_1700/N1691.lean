import Mathlib
namespace LeanMathProofs.Range1651_1700.N1691
noncomputable section
open scoped BigOperators
def survival (r : ℕ → ℝ) (n : ℕ) : ℝ := ∏ i ∈ Finset.range n,(1-r i)
def err (r : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n,survival r i*r i/(i+1:ℕ)
theorem survival_step (r : ℕ → ℝ) (n : ℕ) :
    survival r (n+1) = survival r n*(1-r n) := by simp [survival,Finset.prod_range_succ]
theorem cascade_mass (r : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n,survival r i*r i = 1-survival r n := by
  induction n with
  | zero => simp [survival]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, survival_step]
      ring
theorem survival_nonnegative (r : ℕ → ℝ) (n : ℕ) (h : ∀ i,0≤r i ∧ r i≤1) :
    0≤survival r n := by
  unfold survival
  exact Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (h i).2)
theorem bounded (r : ℕ → ℝ) (n : ℕ) (h : ∀ i,0≤r i ∧ r i≤1) :
    0≤err r n ∧ err r n≤1 := by
  unfold err
  have hp : ∀ i,0≤survival r i*r i := fun i => mul_nonneg (survival_nonnegative r i h) (h i).1
  constructor
  · apply Finset.sum_nonneg
    intro i hi
    exact div_nonneg (hp i) (by positivity)
  · calc
      _ ≤ ∑ i ∈ Finset.range n,survival r i*r i := by
        apply Finset.sum_le_sum
        intro i hi
        apply (div_le_iff₀ (by positivity : 0 < ((i+1:ℕ):ℝ))).mpr
        have hh : (1:ℝ)≤(i+1:ℕ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le i))
        nlinarith [mul_nonneg (hp i) (sub_nonneg.mpr hh)]
      _ = 1-survival r n := cascade_mass r n
      _ ≤ 1 := by linarith [survival_nonnegative r n h]
theorem witness : err (fun _ => 1/2) 2 = 5/8 := by norm_num [err,survival,Finset.sum_range_succ,Finset.prod_range_succ]
#print axioms survival_step
#print axioms cascade_mass
#print axioms survival_nonnegative
#print axioms bounded
#print axioms witness
end
end LeanMathProofs.Range1651_1700.N1691
