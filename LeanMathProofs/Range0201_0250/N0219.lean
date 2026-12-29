import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
/-! Chesneau (2026), Theorem 4.2. https://doi.org/10.28924/ada/ma.6.21 -/
namespace LeanMathProofs.Range0201_0250.N0219
noncomputable def term (a b p q : ℝ) := a^p*b^p*(a^q+b^q)/(a^p+b^p)
theorem gap (a b p q : ℝ) (ha : 0<a) (hb : 0<b) :
    2*term a b p q-(a^(p+q)+b^(p+q)) =
    -(a^p-b^p)*(a^(p+q)-b^(p+q))/(a^p+b^p) := by
  have h : a^p+b^p ≠ 0 := by positivity
  simp only [term,Real.rpow_add ha,Real.rpow_add hb]
  field_simp
  ring
private theorem same (a b p r : ℝ) (ha : 0<a) (hb : 0<b) (h : 0 ≤ p*r) :
    0 ≤ (a^p-b^p)*(a^r-b^r) := by
  rcases mul_nonneg_iff.mp h with ⟨hp,hr⟩ | ⟨hp,hr⟩
  · rcases le_total a b with hab|hba
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow ha.le hab hp)) (sub_nonpos.mpr (Real.rpow_le_rpow ha.le hab hr))
    · exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb.le hba hp)) (sub_nonneg.mpr (Real.rpow_le_rpow hb.le hba hr))
  · rcases le_total a b with hab|hba
    · exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos ha hab hp)) (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos ha hab hr))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos hb hba hp)) (sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos hb hba hr))
private theorem opp (a b p r : ℝ) (ha : 0<a) (hb : 0<b) (h : p*r ≤ 0) :
    (a^p-b^p)*(a^r-b^r) ≤ 0 := by
  rcases mul_nonpos_iff.mp h with ⟨hp,hr⟩ | ⟨hp,hr⟩
  · rcases le_total a b with hab|hba
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.rpow_le_rpow ha.le hab hp)) (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos ha hab hr))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Real.rpow_le_rpow hb.le hba hp)) (sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos hb hba hr))
  · rcases le_total a b with hab|hba
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos ha hab hp)) (sub_nonpos.mpr (Real.rpow_le_rpow ha.le hab hr))
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos hb hba hp)) (sub_nonneg.mpr (Real.rpow_le_rpow hb.le hba hr))
theorem solution (a b c p q : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    (0 ≤ p*(p+q) → term a b p q+term b c p q+term c a p q ≤ a^(p+q)+b^(p+q)+c^(p+q)) ∧
    (p*(p+q) ≤ 0 → a^(p+q)+b^(p+q)+c^(p+q) ≤ term a b p q+term b c p q+term c a p q) := by
  have h1 := gap a b p q ha hb
  have h2 := gap b c p q hb hc
  have h3 := gap c a p q hc ha
  constructor
  · intro h
    have k (x y : ℝ) (hx : 0<x) (hy : 0<y) :
        -(x^p-y^p)*(x^(p+q)-y^(p+q))/(x^p+y^p) ≤ 0 := by
      rw [neg_mul]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (same x y p (p+q) hx hy h)) (by positivity)
    linarith [k a b ha hb,k b c hb hc,k c a hc ha]
  · intro h
    have k (x y : ℝ) (hx : 0<x) (hy : 0<y) :
        0 ≤ -(x^p-y^p)*(x^(p+q)-y^(p+q))/(x^p+y^p) := by
      rw [neg_mul]
      exact div_nonneg (neg_nonneg.mpr (opp x y p (p+q) hx hy h)) (by positivity)
    linarith [k a b ha hb,k b c hb hc,k c a hc ha]
theorem equality_at_equal (a p q : ℝ) (ha : 0<a) :
    term a a p q+term a a p q+term a a p q=a^(p+q)+a^(p+q)+a^(p+q) := by
  have h := gap a a p q ha ha
  simp at h
  linarith
theorem equality_zero_product (a b c p q : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : p*(p+q)=0) :
    term a b p q+term b c p q+term c a p q=a^(p+q)+b^(p+q)+c^(p+q) := by
  have k := solution a b c p q ha hb hc
  exact le_antisymm (k.1 (by linarith)) (k.2 (by linarith))
#print axioms equality_at_equal
#print axioms equality_zero_product
#print axioms gap
#print axioms solution
end LeanMathProofs.Range0201_0250.N0219
