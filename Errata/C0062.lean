import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/- J. Zuo and Y. Ren, JMI 20 (2026), DOI 10.7153/jmi-2026-20-16.
   Counterexamples to the increasing-function clauses in Theorems 2.1
   (p = 1) and 2.3 when negative values of the transformed function are
   permitted. An affine example exposes the zero-denominator issue.
   The general corrected nonnegative result is independently formalized in
   the corresponding numbered module N0442 ZuoRenPowerConvexGap module. -/
namespace LeanMathProofs.Corrections.C0062
open Set
noncomputable section
def bad (x : ℝ) : ℝ := x^2 - 2/5
def chord (g : ℝ → ℝ) (t : ℝ) : ℝ := (1-t)*g 0 + t*g 1
def gap (g : ℝ → ℝ) (m : ℕ) (t : ℝ) : ℝ := (chord g t)^m - (g t)^m

theorem bad_convex : ConvexOn ℝ (Icc (0:ℝ) 1) bad := by
  have H : ConvexOn ℝ (Icc (0:ℝ) 1) (fun x : ℝ => x^2) :=
    (convexOn_pow 2).subset (fun _ hx => hx.1) (convex_Icc _ _)
  simpa [bad, sub_eq_add_neg] using H.add_const (-(2/5))

theorem bad_increasing : StrictMonoOn bad (Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  unfold bad
  have hs : 0 < x+y := by linarith [hx.1]
  nlinarith [mul_pos (sub_pos.mpr hxy) hs]

theorem thm21_counterexample :
    ConvexOn ℝ (Icc (0:ℝ) 1) bad ∧ StrictMonoOn bad (Icc (0:ℝ) 1) ∧
    gap bad 2 (1/2) ≠ 0 ∧
    gap bad 2 (1/4) / gap bad 2 (1/2) > (1-1/4)/(1-1/2) := by
  refine ⟨bad_convex,bad_increasing,?_,?_⟩ <;>
    norm_num [gap,chord,bad]

def eBad (x : ℝ) : ℝ := Real.exp (bad x)
def logGap (g : ℝ → ℝ) (m : ℕ) (t : ℝ) :=
  (Real.log ((g 0)^(1-t)*(g 1)^t))^m - (Real.log (g t))^m

theorem log_gap_eq (m : ℕ) (t : ℝ) : logGap eBad m t = gap bad m t := by
  have h0 : 0 < eBad 0 := Real.exp_pos _
  have h1 : 0 < eBad 1 := Real.exp_pos _
  have ht0 : 0 < (eBad 0)^(1-t) := Real.rpow_pos_of_pos h0 _
  have ht1 : 0 < (eBad 1)^t := Real.rpow_pos_of_pos h1 _
  unfold logGap gap chord
  rw [Real.log_mul ht0.ne' ht1.ne',Real.log_rpow h0,Real.log_rpow h1]
  simp [eBad,Real.log_exp]

theorem thm23_counterexample :
    (∀ x ∈ Icc (0:ℝ) 1, 0 < eBad x) ∧
    StrictMonoOn eBad (Icc (0:ℝ) 1) ∧
    ConvexOn ℝ (Icc (0:ℝ) 1) (fun x => Real.log (eBad x)) ∧
    logGap eBad 2 (1/2) ≠ 0 ∧
    logGap eBad 2 (1/4) / logGap eBad 2 (1/2) > (1-1/4)/(1-1/2) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x _; exact Real.exp_pos _
  · intro x hx y hy hxy; exact Real.exp_lt_exp.mpr (bad_increasing hx hy hxy)
  · simpa [eBad,Real.log_exp] using bad_convex
  · rw [log_gap_eq]; exact thm21_counterexample.2.2.1
  · rw [log_gap_eq,log_gap_eq]; exact thm21_counterexample.2.2.2

theorem affine_denominator_zero (m : ℕ) (t : ℝ) :
    gap (fun x : ℝ => 1+x) m t = 0 := by
  unfold gap chord
  have H : (1-t)*(1+(0:ℝ))+t*(1+1)=1+t := by ring
  rw [H,sub_self]

#print axioms bad_convex
#print axioms bad_increasing
#print axioms thm21_counterexample
#print axioms log_gap_eq
#print axioms thm23_counterexample
#print axioms affine_denominator_zero
end
end LeanMathProofs.Corrections.C0062
