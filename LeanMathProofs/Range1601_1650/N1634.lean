import Mathlib
noncomputable section
namespace LeanMathProofs.Range1601_1650.N1634

open Finset
def smear {ι : Type*} (s : Finset ι) (r : ι → ℝ) :=
  (∑ i ∈ s, Real.exp (r i))/(s.card : ℝ)
theorem retransform {ι : Type*} (s : Finset ι) (r : ι → ℝ) (x : ℝ) :
    (∑ i ∈ s, Real.exp (x+r i))/(s.card : ℝ) = Real.exp x * smear s r := by
  unfold smear
  simp_rw [Real.exp_add]
  rw [← Finset.mul_sum]
  ring
theorem centered_residual_correction {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (hs : s.Nonempty) (hr : ∑ i ∈ s, r i=0) : 1≤smear s r := by
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hx : ∑ i ∈ s, (r i+1) ≤ ∑ i ∈ s, Real.exp (r i) :=
    Finset.sum_le_sum fun i _ => Real.add_one_le_exp (r i)
  rw [Finset.sum_add_distrib,hr] at hx
  simp at hx
  unfold smear
  apply (le_div_iff₀ hc).2
  simpa using hx
#print axioms retransform
#print axioms centered_residual_correction
end LeanMathProofs.Range1601_1650.N1634
