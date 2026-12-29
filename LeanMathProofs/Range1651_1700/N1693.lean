import Mathlib
namespace LeanMathProofs.Range1651_1700.N1693
noncomputable section
open scoped BigOperators
def price {ι : Type*} (s : Finset ι) (p0 p1 q0 q1 : ι → ℝ) := ∑ i ∈ s,(q0 i+q1 i)/2*(p1 i-p0 i)
def quantity {ι : Type*} (s : Finset ι) (p0 p1 q0 q1 : ι → ℝ) := ∑ i ∈ s,(p0 i+p1 i)/2*(q1 i-q0 i)
theorem exact_decomposition {ι : Type*} (s : Finset ι) (p0 p1 q0 q1 : ι → ℝ) :
    price s p0 p1 q0 q1 + quantity s p0 p1 q0 q1 = ∑ i ∈ s, (p1 i*q1 i-p0 i*q0 i) := by
  unfold price quantity
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring
theorem reversal {ι : Type*} (s : Finset ι) (p0 p1 q0 q1 : ι → ℝ) :
    price s p1 p0 q1 q0 = -price s p0 p1 q0 q1 ∧
    quantity s p1 p0 q1 q0 = -quantity s p0 p1 q0 q1 := by
  unfold price quantity
  constructor <;> rw [←Finset.sum_neg_distrib] <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring
theorem witness :
    price ({0}:Finset ℕ) (fun _ => 2) (fun _ => 4) (fun _ => 1) (fun _ => 3) = 4 ∧
    quantity ({0}:Finset ℕ) (fun _ => 2) (fun _ => 4) (fun _ => 1) (fun _ => 3) = 6 := by norm_num [price,quantity]
#print axioms exact_decomposition
#print axioms reversal
#print axioms witness
end
end LeanMathProofs.Range1651_1700.N1693
