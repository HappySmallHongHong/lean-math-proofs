import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic

/-!
# NRICH, And so on - And on - And On
Source: https://nrich.maths.org/problems/and-so-and-and

Compose the function x ↦ 1/(1-x) repeatedly, calling its first occurrence
f₀. Evaluate the 2000th indexed function at 2000. We prove the complete
three-step cycle for every real x other than 0 and 1, including the
nonvanishing of all denominators.
-/

set_option autoImplicit false

namespace LeanMathProofs.Range0001_0050.N0019

noncomputable def step (x : ℝ) : ℝ := 1 / (1 - x)

noncomputable def f (x : ℝ) : ℕ → ℝ
  | 0 => step x
  | n+1 => step (f x n)

lemma step_ne_zero (x : ℝ) (hx1 : x ≠ 1) : step x ≠ 0 := by
  unfold step
  exact div_ne_zero one_ne_zero (sub_ne_zero.mpr (Ne.symm hx1))

lemma step_ne_one (x : ℝ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) : step x ≠ 1 := by
  unfold step
  intro h
  have hs := (div_eq_iff (sub_ne_zero.mpr (Ne.symm hx1))).mp h
  apply hx0
  linarith

lemma step_two (x : ℝ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    step (step x) = (x-1)/x := by
  have hden : 1 - step x ≠ 0 := sub_ne_zero.mpr (Ne.symm (step_ne_one x hx0 hx1))
  change 1 / (1 - step x) = _
  apply (div_eq_iff hden).mpr
  unfold step
  field_simp [hx0, sub_ne_zero.mpr (Ne.symm hx1)]
  ring

theorem step_three (x : ℝ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    step (step (step x)) = x := by
  rw [step_two x hx0 hx1]
  have hden : 1 - (x-1)/x ≠ 0 := by
    intro hc
    have h : (x-1)/x = 1 := by linarith
    have hh := (div_eq_iff hx0).mp h
    linarith
  change 1 / (1 - (x-1)/x) = x
  apply (div_eq_iff hden).mpr
  field_simp [hx0]

/-- Every iterate avoids the two exceptional inputs. -/
theorem f_defined (x : ℝ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (n : ℕ) :
    f x n ≠ 0 ∧ f x n ≠ 1 := by
  induction n with
  | zero =>
      exact ⟨step_ne_zero x hx1, step_ne_one x hx0 hx1⟩
  | succ n ih =>
      exact ⟨step_ne_zero (f x n) ih.2, step_ne_one (f x n) ih.1 ih.2⟩

theorem cycle (x : ℝ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (n : ℕ) :
    f x (n+3) = f x n := by
  change step (step (step (f x n))) = f x n
  exact step_three (f x n) (f_defined x hx0 hx1 n).1 (f_defined x hx0 hx1 n).2

theorem every_third (x : ℝ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (k : ℕ) :
    f x (3*k+2) = x := by
  induction k with
  | zero => exact step_three x hx0 hx1
  | succ k ih =>
      rw [show 3*(k+1)+2 = (3*k+2)+3 by omega, cycle x hx0 hx1, ih]

theorem answer : f 2000 2000 = 2000 := by
  rw [show (2000 : ℕ) = 3*666+2 by decide]
  exact every_third 2000 (by norm_num) (by norm_num) 666

#print axioms f_defined
#print axioms cycle
#print axioms answer

end LeanMathProofs.Range0001_0050.N0019
