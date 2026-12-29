import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open scoped BigOperators
namespace LeanMathProofs.Range0051_0100.N0096
private theorem prod_bound (n : ℕ) (X Y : ℕ → ℝ)
    (hx : ∀ i, 0≤X i) (hy : ∀ i, 0≤Y i) (hxy : ∀ i, Y i≤X i) :
    (∏ i ∈ Finset.range n, (X i+Y i)) ≥
      (∏ i ∈ Finset.range n, X i) + ((2:ℝ)^n-1)*(∏ i ∈ Finset.range n,Y i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ,Finset.prod_range_succ,Finset.prod_range_succ,pow_succ]
    let A := ∏ i ∈ Finset.range n, X i
    let B := ∏ i ∈ Finset.range n, Y i
    have hA : 0≤A := Finset.prod_nonneg (fun i _ => hx i)
    have hB : 0≤B := Finset.prod_nonneg (fun i _ => hy i)
    have hBA : B≤A := Finset.prod_le_prod (fun i _ => hy i) (fun i _ => hxy i)
    have hpow : 1≤(2:ℝ)^n := one_le_pow₀ (by norm_num) 
    have hi := mul_le_mul_of_nonneg_right ih (add_nonneg (hx n) (hy n))
    change _ ≤ _ at hi
    have h1 := mul_nonneg (sub_nonneg.mpr hBA) (hy n)
    have h2 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hpow) hB) (sub_nonneg.mpr (hxy n))
    nlinarith
/-- Crux Mathematicorum 52(8), Problem 5177; finite sequences indexed from zero. -/
theorem crux5177 (n : ℕ) (_hn : 2≤n) (a b : ℕ → ℝ)
    (ha : ∀ i, 0≤a i) (hb : ∀ i, 0≤b i) :
    (2:ℝ)^n*(∏ i ∈ Finset.range n, (a i^2-a i*b i+b i^2)) ≥
      (∏ i ∈ Finset.range n, (a i^2+b i^2)) +
        ((2:ℝ)^n-1)*(∏ i ∈ Finset.range n, (a i-b i)^2) := by
  have h := prod_bound n (fun i => a i^2+b i^2) (fun i => (a i-b i)^2)
    (fun i => by positivity) (fun i => sq_nonneg _) (fun i => by change (a i-b i)^2≤a i^2+b i^2; nlinarith [mul_nonneg (ha i) (hb i)])
  dsimp only at h
  have he (i : ℕ) : a i^2+b i^2+(a i-b i)^2=2*(a i^2-a i*b i+b i^2) := by ring
  simp_rw [he,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range] at h
  exact h
#print axioms crux5177
end LeanMathProofs.Range0051_0100.N0096
