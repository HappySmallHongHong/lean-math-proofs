import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! Warrens, New Interpretations of Cohen's Kappa (2014),
https://doi.org/10.1155/2014/203907, chance-correction function and weighted
coefficients, Lemma 16. Two coefficients with separate chance levels. -/
noncomputable section
namespace LeanMathProofs.Range1051_1100.N1097
structure Agreement where
  a : ℝ
  e : ℝ
  a0 : 0≤a
  a1 : a≤1
  e0 : 0≤e
  e1 : e<1

def corrected (A : Agreement) := (A.a-A.e)/(1-A.e)

def mix (A B : Agreement) (t : ℝ) (ht:0≤t) (ht':t≤1) : Agreement where
  a := t*A.a+(1-t)*B.a
  e := t*A.e+(1-t)*B.e
  a0 := add_nonneg (mul_nonneg ht A.a0) (mul_nonneg (sub_nonneg.mpr ht') B.a0)
  a1 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr A.a1),mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr B.a1)]
  e0 := add_nonneg (mul_nonneg ht A.e0) (mul_nonneg (sub_nonneg.mpr ht') B.e0)
  e1 := by
    by_cases h : t=0
    · simpa [h] using B.e1
    · have hp : 0<t := lt_of_le_of_ne ht (Ne.symm h)
      nlinarith [mul_pos hp (sub_pos.mpr A.e1),mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr B.e1.le)]

theorem weightedCorrection (A B : Agreement) (t : ℝ) (ht:0≤t) (ht':t≤1) :
    corrected (mix A B t ht ht') =
    (t*(1-A.e)*corrected A+(1-t)*(1-B.e)*corrected B)/
      (1-(mix A B t ht ht').e) := by
  unfold corrected
  have ha : 1-A.e≠0 := (sub_pos.mpr A.e1).ne'
  have hb : 1-B.e≠0 := (sub_pos.mpr B.e1).ne'
  have hm : 1-(mix A B t ht ht').e≠0 := (sub_pos.mpr (mix A B t ht ht').e1).ne'
  apply (div_eq_div_iff hm hm).2
  have hA : t*(1-A.e)*((A.a-A.e)/(1-A.e))=t*(A.a-A.e) := by field_simp; ring
  have hB : (1-t)*(1-B.e)*((B.a-B.e)/(1-B.e))=(1-t)*(B.a-B.e) := by field_simp; ring
  rw [hA,hB]
  dsimp [mix]
  ring

def model : Agreement := ⟨3/4,1/2,by norm_num,by norm_num,by norm_num,by norm_num⟩
theorem modelExample : corrected model=1/2 := by norm_num [corrected,model]
#print axioms weightedCorrection
#print axioms mix
#print axioms model
#print axioms modelExample
end LeanMathProofs.Range1051_1100.N1097
