import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/- G. Bennett, Meaningful Inequalities, JMI 1(4) (2007), Prop. 3 Eq. (31),
   https://files.ele-math.com/articles/jmi-01-39.pdf#page=5.
   Shift the source sequence to zero-based indices. -/
namespace LeanMathProofs.Range0601_0650.N0624
open Finset
open scoped BigOperators
theorem solution (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hc : ∀ n, a n * a (n+2) ≤ a (n+1)^2) :
    Antitone (fun n : ℕ => Real.sqrt (a n) /
      (∏ i ∈ range (n+1), a i) ^ (1 / ((n+1:ℕ):ℝ))) := by
  let b (i : ℕ) := Real.log (a i)
  let c (i : ℕ) := ((i:ℝ)-1)*b i - (i:ℝ)*b (i-1)
  let S (n : ℕ) := ∑ i∈range (n+1), b i
  let C (n : ℕ) := ∑ i∈range (n+1), c i
  have hb (n : ℕ) : b n + b (n+2) ≤ 2*b (n+1) := by
    have H := (Real.log_le_log (mul_pos (ha n) (ha (n+2))) (hc n))
    rw [Real.log_mul (ha n).ne' (ha (n+2)).ne', Real.log_pow] at H
    simpa [b] using H
  have hca : Antitone c := by
    apply antitone_nat_of_succ_le
    intro n
    cases n with
    | zero => simp [c]
    | succ n =>
      have h := mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ (n+1:ℕ) by positivity) (show b (n+2)-2*b (n+1)+b n≤0 by linarith [hb n])
      dsimp [c]
      push_cast at *
      change ((n:ℝ)+1+1-1)*b (n+2)-((n:ℝ)+1+1)*b (n+1) ≤ ((n:ℝ)+1-1)*b (n+1)-((n:ℝ)+1)*b n
      nlinarith
  have hC (n : ℕ) : C n=((n+1:ℕ):ℝ)*b n-2*S n := by
    induction n with
    | zero => simp [C,S,c]; ring
    | succ n ih =>
      change (∑ i∈range (n+1+1),c i)=((n+1+1:ℕ):ℝ)*b (n+1)-2*(∑ i∈range (n+1+1),b i)
      rw [sum_range_succ (f := c),sum_range_succ (f := b)]
      change C n+c (n+1)=_-2*(S n+b (n+1))
      rw [ih]
      simp [c]
      ring
  have hmean (n:ℕ) : C (n+1)/((n+2:ℕ):ℝ) ≤ C n/((n+1:ℕ):ℝ) := by
    have h : ∀ i∈range (n+1), c (n+1)≤c i := fun i hi => hca (mem_range.mp hi).le
    have H := sum_le_sum h
    rw [sum_const, card_range, nsmul_eq_mul] at H
    change ((n+1:ℕ):ℝ)*c (n+1) ≤ C n at H
    have he : C (n+1)=C n+c (n+1) := sum_range_succ _ _
    rw [he]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    push_cast at *
    nlinarith
  let R (n:ℕ) := Real.sqrt (a n) / (∏ i∈range (n+1),a i) ^ (1 / ((n+1:ℕ):ℝ))
  have hprod (n:ℕ) : 0 < ∏ i∈range (n+1),a i := prod_pos (fun i _=>ha i)
  have hR (n:ℕ) : 0 < R n := div_pos (Real.sqrt_pos.2 (ha n)) (Real.rpow_pos_of_pos (hprod n) _)
  have hlog (n:ℕ) : Real.log (R n)=C n/((n+1:ℕ):ℝ)/2 := by
    unfold R
    rw [Real.log_div (Real.sqrt_pos.2 (ha n)).ne' (Real.rpow_pos_of_pos (hprod n) _).ne',
      Real.log_sqrt (ha n).le, Real.log_rpow (hprod n), Real.log_prod _ _ (fun i _=> (ha i).ne'), hC]
    change b n/2-1/((n+1:ℕ):ℝ)*S n=_
    have hn : (((n+1):ℕ):ℝ) ≠ 0 := by positivity
    field_simp [hn]
    ring
  apply antitone_nat_of_succ_le
  intro n
  change R (n+1)≤R n
  apply (Real.log_le_log_iff (hR (n+1)) (hR n)).mp
  rw [hlog,hlog]
  exact div_le_div_of_nonneg_right (hmean n) (by norm_num)
#print axioms solution
end LeanMathProofs.Range0601_0650.N0624
