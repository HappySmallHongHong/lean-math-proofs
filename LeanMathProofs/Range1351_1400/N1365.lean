import Mathlib.Tactic
/-! Fisher ideal bilateral price and quantity indices, IMF index-number
manual, factor-reversal test. Four strictly positive expenditures:
a=p0·q0, b=p1·q0, c=p0·q1, d=p1·q1. -/
namespace LeanMathProofs.Range1351_1400.N1365
noncomputable def price (a b c d : ℝ) := Real.sqrt ((b/a)*(d/c))
noncomputable def quantity (a b c d : ℝ) := Real.sqrt ((c/a)*(d/b))

theorem factor_reversal {a b c d : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    price a b c d * quantity a b c d = d/a := by
  have hp : 0≤(b/a)*(d/c) := by positivity
  have hq : 0≤(c/a)*(d/b) := by positivity
  have h : ((b/a)*(d/c))*((c/a)*(d/b))=(d/a)^2 := by
    field_simp
    ring
  unfold price quantity
  rw [← Real.sqrt_mul hp, h, Real.sqrt_sq (by positivity)]

theorem time_reversal {a b c d : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    price a b c d * price d c b a = 1 := by
  have h : ((b/a)*(d/c))*((c/d)*(a/b))=1 := by field_simp; ring
  unfold price
  rw [← Real.sqrt_mul (by positivity : 0≤(b/a)*(d/c)),h,Real.sqrt_one]

theorem between_relatives {a b c d : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h : b/a≤d/c) : b/a≤price a b c d ∧ price a b c d≤d/c := by
  have h₁ : 0≤b/a := by positivity
  have h₂ : 0≤d/c := by positivity
  have hp : 0≤price a b c d := Real.sqrt_nonneg _
  have he : price a b c d ^2=(b/a)*(d/c) := Real.sq_sqrt (by positivity)
  constructor
  · nlinarith [mul_nonneg h₁ (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg h₂ (sub_nonneg.mpr h)]

theorem witness : price 2 4 6 12=2 ∧ quantity 2 4 6 12=3 := by
  norm_num [price,quantity]
#print axioms factor_reversal
#print axioms time_reversal
#print axioms between_relatives
#print axioms witness
end LeanMathProofs.Range1351_1400.N1365
