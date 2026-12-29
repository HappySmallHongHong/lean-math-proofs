import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Intervals
/-! COMC 2014 B4 (p4–5). https://cms.math.ca/wp-content/uploads/2024/06/comc2014-official-solutions-en.pdf#page=4 -/
namespace LeanMathProofs.Range0851_0900.N0870
open Finset
def f (x : ℚ) : ℚ := 1/(x^3+3*x^2+2*x)
def total (n : ℕ) : ℚ := ∑ i ∈ range n, f ((i:ℚ)+1)
theorem telescope (n : ℕ) : total n = 1/4-1/(2*((n:ℚ)+1)*((n:ℚ)+2)) := by
  induction n with
  | zero => norm_num [total]
  | succ n ih =>
    rw [total,sum_range_succ,← total,ih]
    push_cast
    unfold f
    have h0 : 0≤(n:ℚ) := by positivity
    have h1 : 0<(n:ℚ)+1 := by positivity
    have h2 : 0<(n:ℚ)+2 := by positivity
    have h3 : 0<(n:ℚ)+1+1 := by positivity
    have h4 : 0<(n:ℚ)+1+2 := by positivity
    have h5 : 0<((n:ℚ)+1)^3+3*((n:ℚ)+1)^2+2*((n:ℚ)+1) := by positivity
    field_simp [h1.ne',h2.ne',h3.ne',h4.ne',h5.ne']; ring
theorem threshold (n : ℕ) : total n > 503/2014 ↔ 44≤n := by
  rw [telescope]
  have hpos : 0<2*((n:ℚ)+1)*((n:ℚ)+2) := by positivity
  have he : (1:ℚ)/4-(503:ℚ)/2014 = 1/4028 := by norm_num
  rw [show (1:ℚ)/4-1/(2*((n:ℚ)+1)*((n:ℚ)+2)) > 503/2014 ↔
    1/(2*((n:ℚ)+1)*((n:ℚ)+2)) < (1:ℚ)/4-503/2014 by constructor <;> intro hh <;> linarith,he]
  rw [div_lt_div_iff₀ hpos (by norm_num : (0:ℚ)<4028)]
  constructor
  · intro h
    by_contra hn
    have hn43 : n≤43 := by omega
    have hnq : (n:ℚ) ≤43 := by exact_mod_cast hn43
    have hn0 : 0≤(n:ℚ) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hnq) (show 0≤(n:ℚ)+46 by positivity)]
  · intro hn
    have hnq : (44:ℚ)≤n := by exact_mod_cast hn
    nlinarith [sq_nonneg ((n:ℚ)-44)]
#print axioms telescope
#print axioms threshold
end LeanMathProofs.Range0851_0900.N0870
