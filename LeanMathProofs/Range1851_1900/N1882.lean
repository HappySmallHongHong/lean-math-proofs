import Mathlib

/- MERECRemovalWeights — Keshavarz-Ghorabaee et al 2021 §3 Eqs2-6
Actual positive two-criterion beneficial normalization and log removal-effect ranking; exact positive weight comparison and constant criterion zero weight.
https://www.mdpi.com/2073-8994/13/4/525 -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1851_1900.N1882
def full (a b : ℝ) := Real.log (1+(a+b)/2)
def e1 (a b : ℝ) := full a b-Real.log (1+b/2)
def e2 (a b : ℝ) := full a b-Real.log (1+a/2)
def w1 (a b : ℝ) := e1 a b/(e1 a b+e2 a b)
def w2 (a b : ℝ) := e2 a b/(e1 a b+e2 a b)
theorem comparison (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : e1 a b > e2 a b ↔ a > b := by
 unfold e1 e2
 constructor
 · intro h
   have hlog : Real.log (1+b/2) < Real.log (1+a/2) := by linarith
   have h1 := (Real.log_lt_log_iff (by linarith : 0 < 1+b/2) (by linarith : 0 < 1+a/2)).mp hlog
   linarith
 · intro h
   have hlog:=Real.log_lt_log (by linarith : 0 < 1+b/2) (show 1+b/2 < 1+a/2 by linarith)
   linarith
theorem effect_pos_iff (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ e1 a b ∧ (0 < e1 a b ↔ 0 < a) := by
 unfold e1 full
 constructor
 · apply sub_nonneg.mpr; exact Real.log_le_log (by linarith) (by linarith)
 · rw [sub_pos]
   rw [Real.log_lt_log_iff (by linarith : 0 < 1+b/2) (by linarith : 0 < 1+(a+b)/2)]
   constructor <;> intro h <;> linarith
theorem weight_order (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a+b) : w1 a b > w2 a b ↔ a > b := by
 have h1:=effect_pos_iff a b ha hb
 have h2:=effect_pos_iff b a hb ha
 have he : e2 a b=e1 b a := by unfold e1 e2 full; rw [add_comm a b]
 have hd : 0 < e1 a b+e2 a b := by
   rw [he]
   rcases lt_or_ge 0 a with h3|h3
   · linarith [h1.2.mpr h3,h2.1]
   · have h4 : 0 < b := by linarith
     linarith [h2.2.mpr h4,h1.1]
 unfold w1 w2
 change e2 a b/(e1 a b+e2 a b) < e1 a b/(e1 a b+e2 a b) ↔ b < a
 rw [div_lt_div_iff_of_pos_right hd]
 exact comparison a b ha hb
theorem actual_positive_raw : e1 (Real.log 4) 0 > 0 ∧ e2 (Real.log 4) 0=0 ∧ w1 (Real.log 4) 0=1 := by
 have h : 0 < Real.log 4 := Real.log_pos (by norm_num)
 have h1 : 0 < e1 (Real.log 4) 0 := (effect_pos_iff _ _ h.le (by norm_num)).2.mpr h
 have h2 : e2 (Real.log 4) 0=0 := by simp [e2,full]
 exact ⟨h1,h2,by simp [w1,h2,ne_of_gt h1]⟩
def normBenefit (lo x : ℝ) := lo/x
theorem raw_normalization : normBenefit 1 1=1 ∧ normBenefit 1 4=1/4 ∧ normBenefit 2 2=1 ∧
 |Real.log (normBenefit 1 4)|=Real.log 4 := by
 have h : 0<Real.log 4 := Real.log_pos (by norm_num)
 have hlog : Real.log (1/4:ℝ)= -Real.log 4 := by rw [Real.log_div (by norm_num) (by norm_num),Real.log_one]; ring
 norm_num [normBenefit]
 rw [hlog,abs_neg,abs_of_pos h]
#print axioms raw_normalization
#print axioms comparison
#print axioms effect_pos_iff
#print axioms weight_order
#print axioms actual_positive_raw
end LeanMathProofs.Range1851_1900.N1882
