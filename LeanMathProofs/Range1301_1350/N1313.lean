import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open scoped BigOperators
namespace LeanMathProofs.Range1301_1350.N1313
/-! UKMT Hamilton2022 question 4. Ordered marks of 2n students: mean 58, median 80, range 40. Contradiction.
Primary source: https://ukmt.org.uk/wp-content/uploads/2023/08/Hamilton_2022_Paper.pdf#page=3 -/
theorem impossible (n : ℕ) (hn : 0<n) (f : ℕ → ℝ)
    (hm : Monotone f)
    (hmean : (∑ i ∈ Finset.range (2*n), f i) = 116*(n:ℝ))
    (hmed : f (n-1)+f n=160) (hrange : f (2*n-1)-f 0=40) : False := by
  have hmid : 80≤f n := by
    have := hm (Nat.sub_le n 1)
    linarith
  have hhigh : 80≤ f (2*n-1) := le_trans hmid (hm (by omega))
  have hlow : 40≤f 0 := by linarith
  have hlo : (40:ℝ)*(n:ℝ)≤ ∑ i ∈ Finset.range n, f i := by
    calc
      (40:ℝ)*(n:ℝ) = ∑ _i ∈ Finset.range n, (40:ℝ) := by simp [mul_comm]
      _ ≤ ∑ i ∈ Finset.range n, f i := Finset.sum_le_sum (fun i _ => le_trans hlow (hm (Nat.zero_le i)))
  have hhi : (80:ℝ)*(n:ℝ)≤ ∑ i ∈ Finset.range n, f (n+i) := by
    calc
      (80:ℝ)*(n:ℝ) = ∑ _i ∈ Finset.range n, (80:ℝ) := by simp [mul_comm]
      _ ≤ ∑ i ∈ Finset.range n, f (n+i) := Finset.sum_le_sum (fun i _ => le_trans hmid (hm (Nat.le_add_right n i)))
  have ht : (∑ i ∈ Finset.range (2*n), f i) =
      (∑ i ∈ Finset.range n, f i) + (∑ i ∈ Finset.range n, f (n+i)) := by
    rw [two_mul,Finset.sum_range_add]
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  linarith
#print axioms impossible
end LeanMathProofs.Range1301_1350.N1313
