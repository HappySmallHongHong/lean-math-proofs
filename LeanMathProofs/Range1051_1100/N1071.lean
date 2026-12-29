import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! Gul, A Theory of Disappointment Aversion (1991),
https://pages.stern.nyu.edu/~dbackus/Exotic/1Risk/Gul%20disapp%20Ec%20May%2001.pdf#page=12
p677 binary utility lottery with larger outcome h, smaller l, and probability p.
Nonnegative disappointment-aversion parameter β. -/
noncomputable section
namespace LeanMathProofs.Range1051_1100.N1071
structure Lottery where
  high : ℝ
  low : ℝ
  prob : ℝ
  ordered : low<high
  p0 : 0<prob
  p1 : prob<1
def weight (L : Lottery) (β : ℝ) := L.prob/(1+(1-L.prob)*β)
def value (L : Lottery) (β : ℝ) := L.low+weight L β*(L.high-L.low)
theorem expectedRepresentation (L : Lottery) (β : ℝ) (hb:0≤β) :
    value L β =
      L.prob*L.high/(1+(1-L.prob)*β)+
      (1-L.prob)*(1+β)*L.low/(1+(1-L.prob)*β) := by
  have hp : 0<1+(1-L.prob)*β := by
    nlinarith [mul_nonneg (sub_nonneg.mpr L.p1.le) hb]
  unfold value weight
  field_simp
  ring
theorem largerAversionLowerValue (L : Lottery) (x y : ℝ) (hx:0≤x) (hxy:x<y) :
    value L y<value L x := by
  have hy : 0≤y := le_trans hx hxy.le
  have hd : 0<1+(1-L.prob)*x := by nlinarith [mul_nonneg (sub_nonneg.mpr L.p1.le) hx]
  have hden : 1+(1-L.prob)*x<1+(1-L.prob)*y := by
    nlinarith [mul_pos (sub_pos.mpr L.p1) (sub_pos.mpr hxy)]
  have hw : weight L y<weight L x := div_lt_div_of_pos_left L.p0 hd hden
  unfold value
  linarith [mul_lt_mul_of_pos_right hw (sub_pos.mpr L.ordered)]
theorem endogenousEquivalent (L : Lottery) (β : ℝ) (hb : 0≤β) (c : ℝ) :
    c= L.prob*L.high+(1-L.prob)*L.low-β*(1-L.prob)*(c-L.low) ↔ c=value L β := by
  have hd : 0<1+(1-L.prob)*β := by
    nlinarith [mul_nonneg (sub_nonneg.mpr L.p1.le) hb]
  unfold value weight
  constructor
  · intro h
    have he : (c-L.low)*(1+(1-L.prob)*β)=L.prob*(L.high-L.low) := by linarith only [h]
    have he' := (eq_div_iff hd.ne').2 he
    calc
      c = L.low+(c-L.low) := by ring
      _ = L.low+L.prob/(1+(1-L.prob)*β)*(L.high-L.low) := by
        rw [he']
        ring
  · intro h
    rw [h]
    field_simp
    ring
def model : Lottery := ⟨3,0,1/2,by norm_num,by norm_num,by norm_num⟩
theorem modelExample : value model 0=3/2 ∧ value model 1=1 := by
  norm_num [value,weight,model]
#print axioms expectedRepresentation
#print axioms largerAversionLowerValue
#print axioms endogenousEquivalent
#print axioms model
#print axioms modelExample
end LeanMathProofs.Range1051_1100.N1071
