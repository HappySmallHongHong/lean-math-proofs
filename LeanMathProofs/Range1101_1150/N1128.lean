import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
/-! Hampel, The Influence Curve and Its Role in Robust Estimation
(1974), DOI10.1080/01621459.1974.10482962. Three positive thresholds
a<b<c, redescending score on nonnegative residual magnitudes, reflected
oddly for negative residuals. -/
noncomputable section
namespace LeanMathProofs.Range1101_1150.N1128
structure Thresholds where
  a : ℝ
  b : ℝ
  c : ℝ
  a0 : 0<a
  ab : a<b
  bc : b<c
def positiveScore (T : Thresholds) (r : ℝ) :=
  if r≤T.a then r else if r≤T.b then T.a else if r≤T.c then
    T.a*(T.c-r)/(T.c-T.b) else 0
def score (T : Thresholds) (r : ℝ) :=
  if r<0 then -positiveScore T (-r) else positiveScore T r
theorem positiveBound (T : Thresholds) (r : ℝ) (hr:0≤r) :
    0≤positiveScore T r ∧ positiveScore T r≤T.a := by
  unfold positiveScore
  split
  · exact ⟨hr,by assumption⟩
  · split
    · exact ⟨T.a0.le,le_rfl⟩
    · split
      · rename_i hb ha hc
        have hd := sub_pos.mpr T.bc
        constructor
        · exact div_nonneg (mul_nonneg T.a0.le (sub_nonneg.mpr hc)) hd.le
        · apply (div_le_iff₀ hd).2
          nlinarith [mul_nonneg T.a0.le (sub_nonneg.mpr (le_of_not_ge ha))]
      · exact ⟨le_rfl,T.a0.le⟩
theorem rejectsLarge (T : Thresholds) (r : ℝ) (h:T.c<r) : score T r=0 := by
  have h0 : ¬r<0 := by linarith [T.a0,T.ab,T.bc]
  unfold score
  rw [if_neg h0]
  unfold positiveScore
  rw [if_neg (by linarith [T.ab,T.bc]),if_neg (by linarith [T.bc]),if_neg (not_le.mpr h)]
theorem upperDescending (T : Thresholds) (x y : ℝ) (hx:T.b<x) (hxy:x<y) (hy:y≤T.c) :
    positiveScore T y<positiveScore T x := by
  unfold positiveScore
  rw [if_neg (by linarith [T.ab]),if_neg (by linarith),if_pos hy,
      if_neg (by linarith [T.ab]),if_neg (by linarith),if_pos (le_trans hxy.le hy)]
  apply div_lt_div_of_pos_right _ (sub_pos.mpr T.bc)
  nlinarith [mul_pos T.a0 (sub_pos.mpr hxy)]
def model : Thresholds := ⟨1,2,4,by norm_num,by norm_num,by norm_num⟩
theorem concrete : score model 3=1/2 ∧ score model 5=0 := by norm_num [score,positiveScore,model]
#print axioms positiveBound
#print axioms rejectsLarge
#print axioms upperDescending
#print axioms model
#print axioms concrete
end LeanMathProofs.Range1101_1150.N1128
