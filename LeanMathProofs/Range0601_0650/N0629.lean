import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic
namespace LeanMathProofs.Range0601_0650.N0629
open Real
lemma algebra (t : ℝ) (ht : t≠0) :
    2*t+6/t=392/(3*t+100/t) ↔
    t=2 ∨ t= -2 ∨ t=5 ∨ t= -5 := by
  have hd : 3*t+100/t ≠ 0 := by
    intro h
    field_simp [ht] at h
    nlinarith [sq_nonneg t]
  constructor
  · intro h
    field_simp [ht,hd] at h
    have hd' : 3*t*t+100 ≠ 0 := by nlinarith [sq_nonneg t]
    have h := (eq_div_iff hd').mp h
    have he : (t^2-4)*(t^2-25)=0 := by nlinarith only [h]
    rcases mul_eq_zero.mp he with h|h
    · have h' : (t-2)*(t+2)=0 := by nlinarith
      rcases mul_eq_zero.mp h' with hh|hh
      · left; linarith
      · right; left; linarith
    · have h' : (t-5)*(t+5)=0 := by nlinarith
      rcases mul_eq_zero.mp h' with hh|hh
      · right; right; left; linarith
      · right; right; right; linarith
  · rintro (rfl|rfl|rfl|rfl) <;> norm_num
lemma logb_nonzero (x : ℝ) (hx : 0<x) (hx1 : x≠1) : logb 2 x≠0 := by
  unfold logb
  exact div_ne_zero (Real.log_ne_zero.mpr ⟨ne_of_gt hx,hx1,by linarith⟩) (ne_of_gt (Real.log_pos (by norm_num)))
lemma transform (x : ℝ) (hx : 0<x) (hx1 : x≠1) :
    (logb 2 (x^2)+2*logb x 8=392/(logb 2 (x^3)+20*logb x 32)) ↔
       2*logb 2 x+6/logb 2 x=392/(3*logb 2 x+100/logb 2 x) := by
  have he : logb x 2=(logb 2 x)⁻¹ := (inv_logb 2 x).symm
  rw [Real.logb_pow,Real.logb_pow,show (8:ℝ)=2^3 by norm_num,show (32:ℝ)=2^5 by norm_num,
      Real.logb_pow,Real.logb_pow,he]
  push_cast
  have hne := logb_nonzero x hx hx1
  constructor <;> intro h <;> convert h using 2 <;> (field_simp [hne]; ring)
lemma log2_4 : logb 2 (4:ℝ)=2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.logb_pow,Real.logb_self_eq_one (by norm_num)]; norm_num
lemma log2_32 : logb 2 (32:ℝ)=5 := by rw [show (32:ℝ)=2^5 by norm_num,Real.logb_pow,Real.logb_self_eq_one (by norm_num)]; norm_num
lemma log2_inv4 : logb 2 (1/4:ℝ)=-2 := by rw [one_div,Real.logb_inv,log2_4]
lemma log2_inv32 : logb 2 (1/32:ℝ)=-5 := by rw [one_div,Real.logb_inv,log2_32]
theorem solution (x : ℝ) (hx : 0<x) (hx1 : x≠1) :
    (logb 2 (x^2)+2*logb x 8=392/(logb 2 (x^3)+20*logb x 32)) ↔
       x=4 ∨ x=1/4 ∨ x=32 ∨ x=1/32 := by
  rw [transform x hx hx1,algebra _ (logb_nonzero x hx hx1)]
  have inj : ∀ y : ℝ, 0<y → logb 2 x=logb 2 y → x=y := by
    intro y hy he
    exact le_antisymm ((Real.logb_le_logb (by norm_num) hx hy).mp he.le)
      ((Real.logb_le_logb (by norm_num) hy hx).mp he.ge)
  constructor
  · rintro (h|h|h|h)
    · left; exact inj 4 (by norm_num) (h.trans log2_4.symm)
    · right; left; exact inj (1/4) (by norm_num) (h.trans log2_inv4.symm)
    · right; right; left; exact inj 32 (by norm_num) (h.trans log2_32.symm)
    · right; right; right; exact inj (1/32) (by norm_num) (h.trans log2_inv32.symm)
  · rintro (rfl|rfl|rfl|rfl)
    · exact Or.inl log2_4
    · exact Or.inr (Or.inl log2_inv4)
    · exact Or.inr (Or.inr (Or.inl log2_32))
    · exact Or.inr (Or.inr (Or.inr log2_inv32))
#print axioms solution
end LeanMathProofs.Range0601_0650.N0629
