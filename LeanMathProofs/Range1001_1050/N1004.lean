import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Foster and Hart, An Operational Measure of Riskiness (2009),
https://math.huji.ac.il/~hart/papers/risk090512.pdf equation (1).
Binary equiprobable gamble (+a,-b), positive expectation. -/
noncomputable section
namespace LeanMathProofs.Range1001_1050.N1004

structure BinaryGamble where
  a : ℝ
  b : ℝ
  loss_pos : 0 < b
  positive_expectation : b < a

def threshold (g : BinaryGamble) (r : ℝ) : Prop :=
  g.b < r ∧ Real.log (1 + g.a/r) + Real.log (1-g.b/r) = 0

theorem threshold_iff (g : BinaryGamble) (r : ℝ) :
    threshold g r ↔ r = g.a*g.b/(g.a-g.b) := by
  have ha : 0 < g.a := lt_trans g.loss_pos g.positive_expectation
  have hd : 0 < g.a-g.b := sub_pos.mpr g.positive_expectation
  constructor
  · rintro ⟨hr,h⟩
    have rp : 0 < r := lt_trans g.loss_pos hr
    have hp : 0 < 1 + g.a/r := by positivity
    have hq : 0 < 1 - g.b/r := by
      have := (div_lt_one rp).2 hr
      linarith
    rw [← Real.log_mul hp.ne' hq.ne'] at h
    rcases Real.log_eq_zero.mp h with hz | hz | hz
    · exact False.elim ((mul_pos hp hq).ne' hz)
    · field_simp [rp.ne'] at hz
      apply (eq_div_iff hd.ne').2
      nlinarith only [hz]
    · have := mul_pos hp hq
      linarith
  · intro hr
    have hb : g.b < g.a*g.b/(g.a-g.b) := by
      apply (lt_div_iff₀ hd).2
      nlinarith only [mul_pos g.loss_pos g.loss_pos]
    rw [←hr] at hb
    refine ⟨hb, ?_⟩
    have rp : 0 < r := lt_trans g.loss_pos hb
    have hp : 0 < 1+g.a/r := by positivity
    have hq : 0 < 1-g.b/r := by
      have := (div_lt_one rp).2 hb
      linarith
    rw [←Real.log_mul hp.ne' hq.ne']
    have eq : r*(g.a-g.b)=g.a*g.b := (eq_div_iff hd.ne').1 hr
    have q : (1+g.a/r)*(1-g.b/r)=1 := by
      field_simp [rp.ne']
      nlinarith only [eq]
    rw [q, Real.log_one]

def model : BinaryGamble := ⟨2,1,by norm_num,by norm_num⟩
theorem modelThreshold : threshold model 2 := by
  rw [threshold_iff]
  norm_num [model]
#print axioms threshold_iff
#print axioms model
#print axioms modelThreshold
end LeanMathProofs.Range1001_1050.N1004
