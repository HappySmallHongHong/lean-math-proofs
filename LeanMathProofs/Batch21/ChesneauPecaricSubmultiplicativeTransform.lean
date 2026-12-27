import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic
/- Chesneau–Pečarić, OMA10(1) (2026), Theorem6, §2.4,
DOI 10.30538/psrp-oma2026.0188. Both ordered factor bounds. -/
namespace ChesneauPecaricSubmultiplicativeTransform
open MeasureTheory
noncomputable def T (a b n : ℝ) (f g : ℝ → ℝ) (t : ℝ) :=
  ∫ x in a..b, f x ^ n * g (t*x)
theorem solution (a b n : ℝ) (ha : 0≤a) (hab : a≤b) (f g : ℝ → ℝ)
    (hf : ∀ x≥0, 0≤f x)
    (hsub : ∀ x≥0, ∀ y≥0, g (x*y) ≤ g x*g y)
    (hint : ∀ t>0, IntervalIntegrable (fun x => f x ^ n * g (t*x)) volume a b)
    (u v : ℝ) (hu : 0<u) (hv : 0<v) :
    T a b n f g (u*v) ≤ g u*T a b n f g v ∧
    T a b n f g (u*v) ≤ g v*T a b n f g u := by
  have bound (s t : ℝ) (hs : 0<s) (ht : 0<t) :
      T a b n f g (s*t) ≤ g s*T a b n f g t := by
    unfold T
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab (hint _ (mul_pos hs ht)) ((hint _ ht).const_mul _)
    intro x hx
    have hx0 : 0≤x := ha.trans hx.1
    rw [mul_assoc]
    calc
      _ ≤ f x ^ n * (g s * g (t*x)) :=
        mul_le_mul_of_nonneg_left (hsub s hs.le (t*x) (mul_nonneg ht.le hx0)) (Real.rpow_nonneg (hf x hx0) n)
      _ = _ := by ring
  exact ⟨bound u v hu hv, by rw [mul_comm u v]; exact bound v u hv hu⟩
end ChesneauPecaricSubmultiplicativeTransform
#print axioms ChesneauPecaricSubmultiplicativeTransform.solution
