import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-! Zolotarev ideal probability metrics, positive-order, finite-valued separating compound (coupled-variable)
case, as stated in Rachev, Ideal Metrics for Sums of Independent Random
Variables, https://www.math.stonybrook.edu/Videos/Colloquium/PDFs/20120329-Rachev.pdf#page=32 .
A compound metric compares random variables on a common finite sample
space, so regularity under addition has no independence restriction.
Homogeneity of arbitrary order s > 0 and regularity are explicit. We impose
the ordinary triangle inequality, restricting the source semimetric class.
The order bound concerns this restricted class only, not arbitrary semimetrics.
-/
namespace LeanMathProofs.Range0801_0850.N0802
structure Ideal (Ω : Type*) (s : ℝ) where
  positiveOrder : 0 < s
  d : (Ω → ℝ) → (Ω → ℝ) → ℝ
  nonneg : ∀ x y, 0 ≤ d x y
  separation : ∀ x y, d x y = 0 ↔ x = y
  symmetric : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  regular : ∀ x y z, d (x+z) (y+z) ≤ d x y
  homogeneous : ∀ c : ℝ, c ≠ 0 → ∀ x y, d (c • x) (c • y) = |c| ^ s * d x y

theorem translationEquality (D : Ideal Ω s) (x y z : Ω → ℝ) :
    D.d (x+z) (y+z) = D.d x y := by
  apply le_antisymm (D.regular x y z)
  have h := D.regular (x+z) (y+z) (-z)
  simpa using h

theorem twoSum (D : Ideal Ω s) (x y u v : Ω → ℝ) :
    D.d (x+u) (y+v) ≤ D.d x y + D.d u v := by
  have h := D.triangle (x+u) (y+u) (y+v)
  rw [translationEquality D x y u] at h
  have e : D.d (y+u) (y+v) = D.d u v := by
    simpa [add_comm] using translationEquality D u v y
  rw [e] at h
  exact h

theorem weightedTwoSum (D : Ideal Ω s) (x y u v : Ω → ℝ) (a b : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    D.d (a • x+b • u) (a • y+b • v) ≤ |a| ^ s * D.d x y + |b| ^ s * D.d u v := by
  simpa only [D.homogeneous a ha,D.homogeneous b hb] using
    twoSum D (a • x) (a • y) (b • u) (b • v)

theorem order_le_one (D : Ideal Ω s) (x y : Ω → ℝ) (hne : x ≠ y) : s ≤ 1 := by
  have hd : 0 < D.d x y := lt_of_le_of_ne (D.nonneg x y) (Ne.symm (fun h => hne ((D.separation x y).mp h)))
  have h := twoSum D x y x y
  have heq : (2 : ℝ) • x = x+x := two_smul ℝ x
  have heq' : (2 : ℝ) • y = y+y := two_smul ℝ y
  rw [← heq, ← heq', D.homogeneous 2 (by norm_num)] at h
  have hpow : (2 : ℝ) ^ s ≤ 2 := by
    have habs : |(2 : ℝ)| = 2 := by norm_num
    rw [habs] at h
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hn) hd]
  have h' : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (1 : ℝ) := by simpa using hpow
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h'

noncomputable def model : Ideal Bool 1 where
  positiveOrder := by norm_num
  d x y := (|x false-y false|+|x true-y true|)/2
  nonneg := by intro x y; positivity
  separation := by
    intro x y
    constructor
    · intro h
      have h0 := abs_nonneg (x false-y false)
      have h1 := abs_nonneg (x true-y true)
      have e0 : |x false-y false| = 0 := by linarith
      have e1 : |x true-y true| = 0 := by linarith
      funext b
      cases b
      · exact sub_eq_zero.mp (abs_eq_zero.mp e0)
      · exact sub_eq_zero.mp (abs_eq_zero.mp e1)
    · rintro rfl
      simp
  symmetric := by intro x y; rw [abs_sub_comm (x false),abs_sub_comm (x true)]
  triangle := by
    intro x y z
    linarith [abs_sub_le (x false) (y false) (z false),abs_sub_le (x true) (y true) (z true)]
  regular := by intro x y z; simp [Pi.add_apply]
  homogeneous := by
    intro c _ x y
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul,Real.rpow_one]
    ring

theorem concrete : model.d (fun b => if b then 2 else 0) (fun _ => 1) = 1 := by
  norm_num [model]
#print axioms translationEquality
#print axioms twoSum
#print axioms weightedTwoSum
#print axioms order_le_one
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0801_0850.N0802
