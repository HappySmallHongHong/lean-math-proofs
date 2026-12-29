import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-! Aumann–Serrano, An Economic Index of Riskiness, JPE116 (2008),
§III, Duality, Positive Homogeneity, Theorem A:
https://pages.stern.nyu.edu/~dbackus/GE_asset_pricing/disasters/AumannSerano%20risk%20JPE%2008.pdf
Restricted binary ±t gambles with win probability p∈(1/2,1), t>0;
agents of constant absolute risk aversion 1/r (r>0). Acceptance is
strict expected utility improvement (equivalently expected exponential
of negative payoff/r is less than one). We verify the source risk index
in this domain and derive the necessary ordering implication of duality.
No claim about all utility functions or distributions.
-/
namespace LeanMathProofs.Range0801_0850.N0806
def valid (t p : ℝ) : Prop := 0<t ∧ 1/2<p ∧ p<1
def accepts (t p r : ℝ) : Prop :=
  p*Real.exp (-t/r)+(1-p)*Real.exp (t/r)<1
noncomputable def risk (t p : ℝ) : ℝ := t/Real.log (p/(1-p))

theorem logPositive (p : ℝ) (hp : 1/2<p) (hp1 : p<1) :
    0<Real.log (p/(1-p)) := Real.log_pos ((lt_div_iff₀ (sub_pos.mpr hp1)).mpr (by linarith))

theorem riskPositive (t p : ℝ) (h : valid t p) : 0<risk t p :=
  div_pos h.1 (logPositive p h.2.1 h.2.2)

theorem homogeneousRisk (t p k : ℝ) : risk (k*t) p = k*risk t p := by
  unfold risk
  rw [mul_div_assoc]

theorem threshold (t p r : ℝ) (h : valid t p) (hr : 0<r) :
    accepts t p r ↔ risk t p<r := by
  let z := Real.exp (t/r)
  have hz : 0<z := Real.exp_pos _
  have hz1 : 1<z := Real.one_lt_exp_iff.mpr (div_pos h.1 hr)
  have hp1 : 0<1-p := sub_pos.mpr h.2.2
  have hp : 0<p := by linarith [h.2.1]
  have hlog := logPositive p h.2.1 h.2.2
  have fact : (p*z⁻¹+(1-p)*z-1)*z=(z-1)*((1-p)*z-p) := by
    field_simp [hz.ne']; ring
  have hexp : accepts t p r ↔ z<p/(1-p) := by
    unfold accepts
    rw [show -t/r=-(t/r) by ring,Real.exp_neg]
    change p*z⁻¹+(1-p)*z<1 ↔ z<p/(1-p)
    constructor
    · intro ha
      have hh : (p*z⁻¹+(1-p)*z-1)*z<0 := mul_neg_of_neg_of_pos (sub_neg.mpr ha) hz
      rw [fact] at hh
      have hk := neg_of_mul_neg_right hh (sub_nonneg.mpr hz1.le)
      apply (lt_div_iff₀ hp1).mpr
      linarith
    · intro ha
      have hh := (lt_div_iff₀ hp1).mp ha
      have hk : (z-1)*((1-p)*z-p)<0 :=
        mul_neg_of_pos_of_neg (sub_pos.mpr hz1) (by linarith)
      rw [← fact] at hk
      have hj := neg_of_mul_neg_left hk hz.le
      linarith
  rw [hexp]
  change Real.exp (t/r)<p/(1-p) ↔ t/Real.log (p/(1-p))<r
  rw [← Real.lt_log_iff_exp_lt (div_pos hp hp1),div_lt_iff₀ hr,div_lt_iff₀ hlog,mul_comm r]

structure Index where
  q : ℝ → ℝ → ℝ
  positive : ∀ t p, valid t p → 0<q t p
  homogeneous : ∀ t p k, valid t p → 0<k → q (k*t) p=k*q t p
  duality : ∀ t p u v r s, valid t p → valid u v → 0<r → r≤s →
    q u v<q t p → accepts t p r → accepts u v s

theorem necessaryOrder (I : Index) (t p u v : ℝ) (hg : valid t p) (hh : valid u v)
    (hq : I.q u v<I.q t p) : risk u v≤risk t p := by
  by_contra! hr
  let r := (risk t p+risk u v)/2
  have hr0 : 0<r := by dsimp [r]; linarith [riskPositive t p hg,riskPositive u v hh]
  have hag : accepts t p r := (threshold _ _ _ hg hr0).mpr (by dsimp [r]; linarith)
  have hah := I.duality t p u v r r hg hh hr0 le_rfl hq hag
  have hlt := (threshold _ _ _ hh hr0).mp hah
  dsimp [r] at hlt
  linarith

noncomputable def model : Index where
  q := risk
  positive := riskPositive
  homogeneous := by intro t p k _ _; exact homogeneousRisk _ _ _
  duality := by
    intro t p u v r s hg hh hr hrs hq ha
    exact (threshold _ _ _ hh (lt_of_lt_of_le hr hrs)).mpr
      (lt_of_lt_of_le (lt_trans hq ((threshold _ _ _ hg hr).mp ha)) hrs)

theorem concrete : risk 1 (2/3)=1/Real.log 2 := by
  unfold risk
  rw [show (2/3:ℝ)/(1-2/3)=2 by norm_num]

#print axioms riskPositive
#print axioms homogeneousRisk
#print axioms threshold
#print axioms necessaryOrder
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0801_0850.N0806
