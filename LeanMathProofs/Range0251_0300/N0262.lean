import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! Zhang and Xi (2026), Theorem 3.8, greater-than direction and corrected converse direction.
https://inequalmath.com/index.php/pub/article/download/42/72/542 -/
namespace LeanMathProofs.Range0251_0300.N0262
private theorem pair_identity (a b r : ℝ) (ha : 0<a) (hb : 0<b) :
    a^r+b^r=2*Real.exp (r*((Real.log a+Real.log b)/2))*Real.cosh (r*((Real.log a-Real.log b)/2)) := by
  rw [Real.rpow_def_of_pos ha,Real.rpow_def_of_pos hb,Real.cosh_eq]
  have h1 : Real.exp (r*((Real.log a+Real.log b)/2))*Real.exp (r*((Real.log a-Real.log b)/2))=Real.exp (Real.log a*r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (r*((Real.log a+Real.log b)/2))*Real.exp (-(r*((Real.log a-Real.log b)/2)))=Real.exp (Real.log b*r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  nlinarith only [h1,h2]
private theorem reduction (a b p q : ℝ) (ha : 0<a) (hb : 0<b) :
    (a^q+b^q ≤ (Real.sqrt (a*b))^(q-p)*(a^p+b^p)) ↔
    Real.cosh (q*((Real.log a-Real.log b)/2)) ≤ Real.cosh (p*((Real.log a-Real.log b)/2)) := by
  rw [pair_identity a b q ha hb,pair_identity a b p ha hb,Real.rpow_def_of_pos (Real.sqrt_pos.2 (mul_pos ha hb)),
    Real.log_sqrt (mul_nonneg ha.le hb.le),Real.log_mul ha.ne' hb.ne']
  have he : Real.exp ((Real.log a+Real.log b)/2*(q-p))*(2*Real.exp (p*((Real.log a+Real.log b)/2))) =
       2*Real.exp (q*((Real.log a+Real.log b)/2)) := by
    rw [show Real.exp ((Real.log a+Real.log b)/2*(q-p))*(2*Real.exp (p*((Real.log a+Real.log b)/2))) =
      2*(Real.exp ((Real.log a+Real.log b)/2*(q-p))*Real.exp (p*((Real.log a+Real.log b)/2))) by ring,← Real.exp_add]
    congr 2
    ring
  rw [← mul_assoc,he]
  exact mul_le_mul_left (by positivity)
private theorem reduction_rev (a b p q : ℝ) (ha : 0<a) (hb : 0<b) :
    ((Real.sqrt (a*b))^(q-p)*(a^p+b^p) ≤ a^q+b^q) ↔
    Real.cosh (p*((Real.log a-Real.log b)/2)) ≤ Real.cosh (q*((Real.log a-Real.log b)/2)) := by
  rw [pair_identity a b q ha hb,pair_identity a b p ha hb,Real.rpow_def_of_pos (Real.sqrt_pos.2 (mul_pos ha hb)),
    Real.log_sqrt (mul_nonneg ha.le hb.le),Real.log_mul ha.ne' hb.ne']
  have he : Real.exp ((Real.log a+Real.log b)/2*(q-p))*(2*Real.exp (p*((Real.log a+Real.log b)/2))) =
       2*Real.exp (q*((Real.log a+Real.log b)/2)) := by
    rw [show Real.exp ((Real.log a+Real.log b)/2*(q-p))*(2*Real.exp (p*((Real.log a+Real.log b)/2))) =
      2*(Real.exp ((Real.log a+Real.log b)/2*(q-p))*Real.exp (p*((Real.log a+Real.log b)/2))) by ring,← Real.exp_add]
    congr 2
    ring
  rw [← mul_assoc,he]
  exact mul_le_mul_left (by positivity)
theorem solution (p q : ℝ) (hpq : p<q) :
    (∀ a b : ℝ, 0<a → 0<b → a^q+b^q ≤ (Real.sqrt (a*b))^(q-p)*(a^p+b^p)) ↔ p+q≤0 := by
  constructor
  · intro h
    have hh := (reduction (Real.exp 1) (Real.exp (-1)) p q (Real.exp_pos _) (Real.exp_pos _)).mp
      (h _ _ (Real.exp_pos _) (Real.exp_pos _))
    rw [Real.log_exp,Real.log_exp] at hh
    norm_num at hh
    have hs := sq_le_sq.mpr hh
    by_contra! hn
    have hx := mul_pos hn (sub_pos.mpr hpq)
    nlinarith [sq_abs p,sq_abs q]
  · intro h a b ha hb
    apply (reduction a b p q ha hb).mpr
    apply Real.cosh_le_cosh.mpr
    rw [abs_mul,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have hk := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hpq.le) h
    apply sq_le_sq.mp
    nlinarith only [hk]
theorem original_direction (p q : ℝ) (hpq : p<q) :
    (∀ a b : ℝ, 0<a → 0<b → a^q+b^q ≤ (Real.sqrt (a*b))^(q-p)*(a^p+b^p)) ↔ p≤0 ∧ p+q≤0 := by
  rw [solution p q hpq]
  constructor
  · intro h
    exact ⟨by linarith,h⟩
  · exact And.right
theorem corrected_reverse (p q : ℝ) (hpq : p<q) :
    (∀ a b : ℝ, 0<a → 0<b → (Real.sqrt (a*b))^(q-p)*(a^p+b^p) ≤ a^q+b^q) ↔ 0≤p+q := by
  constructor
  · intro h
    have hh := (reduction_rev (Real.exp 1) (Real.exp (-1)) p q (Real.exp_pos _) (Real.exp_pos _)).mp
      (h _ _ (Real.exp_pos _) (Real.exp_pos _))
    rw [Real.log_exp,Real.log_exp] at hh
    norm_num at hh
    have hs := sq_le_sq.mpr hh
    by_contra! hn
    have hx := mul_neg_of_pos_of_neg (sub_pos.mpr hpq) hn
    nlinarith only [hs,hx]
  · intro h a b ha hb
    apply (reduction_rev a b p q ha hb).mpr
    apply Real.cosh_le_cosh.mpr
    rw [abs_mul,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply sq_le_sq.mp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hpq.le) h]
theorem counterexample_to_printed_extra_condition :
    (∀ a b : ℝ, 0<a → 0<b → (Real.sqrt (a*b))^((2:ℝ)-(-1))*(a^(-1:ℝ)+b^(-1:ℝ)) ≤ a^(2:ℝ)+b^(2:ℝ)) ∧
    ¬ (0≤(-1:ℝ)) := by
  exact ⟨(corrected_reverse (-1) 2 (by norm_num)).mpr (by norm_num),by norm_num⟩
#print axioms corrected_reverse
#print axioms counterexample_to_printed_extra_condition
#print axioms solution
#print axioms original_direction
end LeanMathProofs.Range0251_0300.N0262
