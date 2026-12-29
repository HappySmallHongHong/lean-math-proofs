import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Coeff
/-! CMS COMC 2021 B2, official solutions p.3.
https://cms.math.ca/wp-content/uploads/2024/06/comc2021-official-solutions-en.pdf#page=4
Coefficient of x^2021 in the product of the degree-2021 weighted sum and alternating sum. -/
namespace LeanMathProofs.Range0901_0950.N0929
open Finset Polynomial
open scoped BigOperators
noncomputable def A (n : ℕ) : ℤ[X] := ∑ i∈range (n+1), monomial i (i:ℤ)
noncomputable def B (n : ℕ) : ℤ[X] := ∑ i∈range (n+1), monomial i (if Even i then -1 else 1)
theorem a_coeff (n i : ℕ) (h : i≤n) : (A n).coeff i = (i:ℤ) := by
  simp [A,finset_sum_coeff,coeff_monomial,show i<n+1 by omega]
theorem b_coeff (n i : ℕ) (h : i≤n) : (B n).coeff i = if Even i then -1 else 1 := by
  simp [B,finset_sum_coeff,coeff_monomial,show i<n+1 by omega]
theorem coeff_formula (n : ℕ) : (A n * B n).coeff n =
    ∑ i∈range (n+1), (i:ℤ)*(if Even (n-i) then -1 else 1) := by
  rw [Polynomial.coeff_mul,Nat.antidiagonal_eq_map,Finset.sum_map]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  simp [a_coeff n i (by omega),b_coeff n (n-i) (by omega)]
theorem sum_odd (k : ℕ) :
    (∑ i∈range (2*k+2), (i:ℤ)*(if Even (2*k+1-i) then -1 else 1)) = -(k:ℤ)-1 := by
  have hterm (i : ℕ) (hi : i<2*k+2) :
      (if Even (2*k+1-i) then (-1:ℤ) else 1) = if Even i then 1 else -1 := by
    have he : Even (2*k+1-i) ↔ ¬Even i := by
      rw [Nat.even_iff,Nat.even_iff]
      omega
    by_cases hh : Even i <;> simp [he,hh]
  have hs : (∑ i∈range (2*k+2), (i:ℤ)*(if Even (2*k+1-i) then -1 else 1)) =
      ∑ i∈range (2*k+2), (i:ℤ)*(if Even i then 1 else -1) := by
    apply sum_congr rfl
    intro i hi; rw [hterm i (mem_range.mp hi)]
  rw [hs]
  clear hs hterm
  induction k with
  | zero => norm_num [sum_range_succ]
  | succ k ih =>
    have he : 2*(k+1)+2 = (2*k+2)+1+1 := by omega
    rw [he,sum_range_succ,sum_range_succ,ih]
    have h₀ : Even (2*k+2) := by rw [Nat.even_iff]; omega
    have h₁ : ¬Even (2*k+2+1) := by rw [Nat.even_iff]; omega
    simp [h₀,h₁]
    ring
theorem answer : (A 2021 * B 2021).coeff 2021 = -1011 := by
  rw [coeff_formula]
  exact sum_odd 1010
#print axioms answer
end LeanMathProofs.Range0901_0950.N0929
