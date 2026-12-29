import Mathlib

open scoped BigOperators

noncomputable section

namespace LeanMathProofs.Range1451_1500.N1462

def lower (p : ℝ) (a : ℕ → ℝ) (k : ℕ) : ℝ := (1-p) * ∑ i ∈ Finset.range k, p^i * a i
def upper (p : ℝ) (a : ℕ → ℝ) (k : ℕ) : ℝ := lower p a k + p^k

 theorem nested_step (p : ℝ) (a : ℕ → ℝ) (k : ℕ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 ≤ a k) (ha1 : a k ≤ 1) : lower p a k ≤ lower p a (k+1) ∧ upper p a (k+1) ≤ upper p a k := by
  have hpn : 0 ≤ p^k := pow_nonneg hp _
  have hδ : 0 ≤ (1-p)*p^k := mul_nonneg (by linarith) hpn
  unfold upper lower
  rw [Finset.sum_range_succ]
  rw [pow_succ]
  constructor
  · nlinarith [mul_nonneg hδ ha]
  · nlinarith [mul_nonneg hδ (sub_nonneg.mpr ha1)]

 theorem exact_width (p : ℝ) (a : ℕ → ℝ) (k : ℕ) : upper p a k - lower p a k = p^k := by
  unfold upper
  ring

 theorem nondegenerate_prefix : lower (1/2) (fun _ => 1/2) 1 = 1/4 ∧ upper (1/2) (fun _ => 1/2) 1 = 3/4 := by
  norm_num [lower, upper, Finset.sum_range_succ]

theorem valid_bounds (p : ℝ) (a : ℕ → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1) (k : ℕ) :
    0 ≤ lower p a k ∧ lower p a k ≤ upper p a k ∧ upper p a k ≤ 1 := by
  have hwidth : ∀ j : ℕ, lower p a j ≤ upper p a j := by intro j; unfold upper; linarith [pow_nonneg hp j]
  refine ⟨?_,hwidth k,?_⟩
  · induction k with
    | zero => simp [lower]
    | succ k ih =>
      exact le_trans ih (nested_step p a k hp hp1 (ha k).1 (ha k).2).1
  · induction k with
    | zero => simp [upper,lower]
    | succ k ih =>
      exact le_trans (nested_step p a k hp hp1 (ha k).1 (ha k).2).2 ih

#print axioms valid_bounds
#print axioms nested_step
#print axioms exact_width
#print axioms nondegenerate_prefix

end LeanMathProofs.Range1451_1500.N1462
