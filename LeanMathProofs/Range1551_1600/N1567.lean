import Mathlib
open BigOperators
namespace LeanMathProofs.Range1551_1600.N1567
noncomputable def price {ι : Type*} (s : Finset ι) (p q P Q : ι → ℝ) :=
  ∑ i ∈ s, (Q i+q i)*(P i-p i)/2
noncomputable def quantity {ι : Type*} (s : Finset ι) (p q P Q : ι → ℝ) :=
  ∑ i ∈ s, (P i+p i)*(Q i-q i)/2
theorem decomposition {ι : Type*} (s : Finset ι) (p q P Q : ι → ℝ) :
    (∑ i ∈ s, P i*Q i) - (∑ i ∈ s, p i*q i) = price s p q P Q + quantity s p q P Q := by
  unfold price quantity
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi; ring
theorem reversal {ι : Type*} (s : Finset ι) (p q P Q : ι → ℝ) :
    price s P Q p q = -price s p q P Q ∧ quantity s P Q p q = -quantity s p q P Q := by
  constructor
  · unfold price
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intros; ring
  · unfold quantity
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intros; ring
theorem unchangedPrices {ι : Type*} (s : Finset ι) (p q Q : ι → ℝ) :
    price s p q p Q=0 := by simp [price]
theorem unchangedQuantities {ι : Type*} (s : Finset ι) (p q P : ι → ℝ) :
    quantity s p q P q=0 := by simp [quantity]
#print axioms decomposition
#print axioms reversal
#print axioms unchangedPrices
#print axioms unchangedQuantities
end LeanMathProofs.Range1551_1600.N1567
