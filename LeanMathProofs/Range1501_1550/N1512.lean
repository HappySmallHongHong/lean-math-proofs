import Mathlib

/-! Binary Bayes plug-in regret bound for every conditional probability, with finite weighted L1 aggregation.
Source: https://www.stat.cmu.edu/~ryantibs/statml/lectures/nonpar.pdf#page=35 (§8.1 pp35–36 Eq41). -/
namespace LeanMathProofs.Range1501_1550.N1512

open scoped BigOperators
noncomputable def risk (p q : ℝ) := if q ≥ 1/2 then 1-p else p
theorem conditional_regret (p q : ℝ) (_hp : 0 ≤ p) (_hp' : p ≤ 1) :
    0 ≤ risk p q - risk p p ∧ risk p q - risk p p ≤ 2*|p-q| := by
  unfold risk
  split_ifs <;> constructor <;> (try nlinarith [le_abs_self (p-q), neg_le_abs (p-q)])
theorem finite_regret {ι : Type*} (s : Finset ι) (w p q : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) :
    (∑ i ∈ s, w i * (risk (p i) (q i) - risk (p i) (p i))) ≤
      2 * ∑ i ∈ s, w i * |p i-q i| := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := mul_le_mul_of_nonneg_left (conditional_regret (p i) (q i) (hp i hi).1 (hp i hi).2).2 (hw i hi)
  nlinarith
theorem finite_l2_regret {ι : Type*} (s : Finset ι) (w p q : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i ∈ s, w i = 1)
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) :
    (∑ i ∈ s, w i * (risk (p i) (q i) - risk (p i) (p i))) ≤
      2 * Real.sqrt (∑ i ∈ s, w i * (p i-q i)^2) := by
  have C := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i)*|p i-q i|)
  simp only [mul_pow,Real.sq_sqrt (hw _),sq_abs] at C
  have HH : (∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i)*|p i-q i|)) =
      ∑ i ∈ s, w i * |p i-q i| := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc,← pow_two,Real.sq_sqrt (hw i)]
  rw [HH,hW,Real.sqrt_one,one_mul] at C
  exact (finite_regret s w p q (fun i _ => hw i) hp).trans (mul_le_mul_of_nonneg_left C (by norm_num))
#print axioms finite_l2_regret
#print axioms conditional_regret
#print axioms finite_regret

end LeanMathProofs.Range1501_1550.N1512
