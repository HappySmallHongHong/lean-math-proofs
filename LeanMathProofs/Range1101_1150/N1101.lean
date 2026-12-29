import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
/-! Gneiting and Raftery, Strictly Proper Scoring Rules, Prediction, and
Estimation (2007), https://sites.stat.washington.edu/people/raftery/Research/PDF/Gneiting2007jasa.pdf
§6.2 interval score. Binary observation distribution on {0,1}; report interval in [0,1]. -/
noncomputable section
namespace LeanMathProofs.Range1101_1150.N1101
structure BinaryForecast where
  p : ℝ
  alpha : ℝ
  p0 : 0<p
  p1 : p<1
  a0 : 0<alpha
  a1 : alpha<1
def score (alpha l u y : ℝ) :=
  u-l+2/alpha*(max 0 (l-y)+max 0 (y-u))
def expected (F : BinaryForecast) (l u : ℝ) :=
  F.p*score F.alpha l u 0+(1-F.p)*score F.alpha l u 1
theorem difference (F : BinaryForecast) (l u : ℝ)
    (hl:0≤l) (hlu:l≤u) (hu:u≤1) :
    expected F l u-expected F 0 1 =
      (2*F.p/F.alpha-1)*l+(2*(1-F.p)/F.alpha-1)*(1-u) := by
  unfold expected score
  have hu0 : 0≤u := le_trans hl hlu
  have hl1 : l≤1 := le_trans hlu hu
  simp only [sub_zero,zero_sub,sub_self,max_self,zero_add,add_zero]
  rw [max_eq_right hl,max_eq_left (by linarith : -u≤0),max_eq_left (by linarith : l-1≤0),
    max_eq_right (by linarith : 0≤1-u)]
  norm_num
  ring
theorem optimal (F : BinaryForecast) (l u : ℝ) (hl:0≤l) (hlu:l≤u) (hu:u≤1)
    (hp:F.alpha/2<F.p) (hq:F.alpha/2<1-F.p) :
    expected F 0 1≤expected F l u ∧
      (expected F l u=expected F 0 1 ↔ l=0 ∧ u=1) := by
  have h := difference F l u hl hlu hu
  have hc : 0<2*F.p/F.alpha-1 := by
    have e := (lt_div_iff₀ F.a0).2 (show 1*F.alpha<2*F.p by linarith)
    linarith
  have hd : 0<2*(1-F.p)/F.alpha-1 := by
    have e := (lt_div_iff₀ F.a0).2 (show 1*F.alpha<2*(1-F.p) by linarith)
    linarith
  have h1 := mul_nonneg hc.le hl
  have h2 := mul_nonneg hd.le (sub_nonneg.mpr hu)
  refine ⟨by linarith,?_⟩
  constructor
  · intro k
    have h3 : (2*F.p/F.alpha-1)*l=0 := by linarith
    have h4 : (2*(1-F.p)/F.alpha-1)*(1-u)=0 := by linarith
    exact ⟨(mul_eq_zero.mp h3).resolve_left hc.ne',by linarith [(mul_eq_zero.mp h4).resolve_left hd.ne']⟩
  · rintro ⟨rfl,rfl⟩; rfl
def model : BinaryForecast := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by norm_num⟩
theorem modelStrict : expected model 0 1 < expected model (1/4) (3/4) := by
  norm_num [expected,score,model,max_def]
#print axioms difference
#print axioms optimal
#print axioms model
#print axioms modelStrict
end LeanMathProofs.Range1101_1150.N1101
