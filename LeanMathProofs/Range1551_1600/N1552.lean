import Mathlib

open scoped BigOperators
namespace LeanMathProofs.Range1551_1600.N1552

-- Smirnov, DML 18 (2026), Lemma 3.1 (degree-incidence optimization subproblem).
theorem subcubic_defect_bound (α β γ : ℝ) (x12 x13 x23 L : ℕ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h1 : α > γ) (h2 : 2*γ > β) (h3 : 2*α > β+γ)
    (hL : x12+x13=L)
    (hzero : L=0 → 4≤x23)
    (hone : L=1 → 3≤x13+x23)
    (htwo : L=2 → 2≤x12+x23 ∧ 1≤x13+x23)
    (hβa : β≥α) :
    β+2*γ ≤ α*x12+β*x13+γ*x23 := by
  have hn12 : (0:ℝ)≤x12 := by positivity
  have hn13 : (0:ℝ)≤x13 := by positivity
  have hn23 : (0:ℝ)≤x23 := by positivity
  by_cases h0 : L=0
  · have h := hzero h0
    have hh : (4:ℝ)≤x23 := by exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_left hh hγ.le
    nlinarith
  by_cases h1L : L=1
  · have h := hone h1L
    by_cases hx : x12=0
    · have hx13 : x13=1 := by omega
      have hx23 : 2≤x23 := by omega
      have hh : (2:ℝ)≤x23 := by exact_mod_cast hx23
      rw [hx,hx13]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hh hγ.le]
    · have hx12 : x12=1 := by omega
      have hx13 : x13=0 := by omega
      have hx23 : 3≤x23 := by omega
      have hh : (3:ℝ)≤x23 := by exact_mod_cast hx23
      rw [hx12,hx13]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hh hγ.le]
  by_cases h2L : L=2
  · have h := htwo h2L
    have hx : x12=0 ∨ x12=1 ∨ x12=2 := by omega
    rcases hx with hx|hx|hx
    · have hx13 : x13=2 := by omega
      have hx23 : 2≤x23 := by omega
      have hh : (2:ℝ)≤x23 := by exact_mod_cast hx23
      rw [hx,hx13]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hh hγ.le]
    · have hx13 : x13=1 := by omega
      have hx23 : 1≤x23 := by omega
      have hh : (1:ℝ)≤x23 := by exact_mod_cast hx23
      rw [hx,hx13]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hh hγ.le]
    · have hx13 : x13=0 := by omega
      have hx23 : 1≤x23 := by omega
      have hh : (1:ℝ)≤x23 := by exact_mod_cast hx23
      rw [hx,hx13]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hh hγ.le]
  · have hh : (3:ℝ) ≤ (x12:ℝ)+x13 := by exact_mod_cast (show 3≤x12+x13 by omega)
    have hm := mul_le_mul_of_nonneg_left hh hα.le
    have hm2 := mul_le_mul_of_nonneg_right hβa hn13
    nlinarith

#print axioms subcubic_defect_bound

end LeanMathProofs.Range1551_1600.N1552
