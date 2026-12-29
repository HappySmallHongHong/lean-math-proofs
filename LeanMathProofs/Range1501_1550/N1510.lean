import Mathlib

/-! Patton, Ziegel & Chen, Dynamic Semiparametric Models for Expected Shortfall
(and Value-at-Risk), Eq. (6), Proposition 1 and its subsequent scaling identity.
Source https://arxiv.org/pdf/1707.05108#page=6 and #page=30.
FZ0 score in positive-part form, scale-shift and loss-difference invariance;
finite two-point model extension of the minimizing-score interpretation.
No claim about estimation, continuous-density assumptions, trading, or asymptotics. -/
namespace LeanMathProofs.Range1501_1550.N1510

noncomputable def score (alpha y v e : ℝ) :=
  -max (v-y) 0/(alpha*e) + v/e + Real.log (-e)-1

theorem indicator_equivalence (alpha y v e : ℝ) :
    score alpha y v e =
      -(if y ≤ v then v-y else 0)/(alpha*e) + v/e + Real.log (-e)-1 := by
  unfold score
  by_cases h : y ≤ v
  · rw [if_pos h,max_eq_left (sub_nonneg.mpr h)]
  · rw [if_neg h,max_eq_right (sub_nonpos.mpr (le_of_lt (lt_of_not_ge h)))]

theorem scale_shift (alpha y v e k : ℝ) (ha : 0 < alpha) (he : e < 0) (hk : 0 < k) :
    score alpha (k*y) (k*v) (k*e) = score alpha y v e + Real.log k := by
  have E : max (k*v-k*y) 0 = k*max (v-y) 0 := by
    calc
      _ = max (k*(v-y)) (k*0) := by ring_nf
      _ = _ := (mul_max_of_nonneg (v-y) 0 hk.le).symm
  have L : Real.log (-(k*e)) = Real.log k + Real.log (-e) := by
    rw [show -(k*e) = k*(-e) by ring, Real.log_mul hk.ne' (neg_ne_zero.mpr he.ne)]
  unfold score
  rw [E,L]
  field_simp [ha.ne',he.ne,hk.ne']
  ring

theorem comparison_invariance (alpha y v1 v2 e1 e2 k : ℝ) (ha : 0 < alpha)
    (he1 : e1 < 0) (he2 : e2 < 0) (hk : 0 < k) :
    score alpha (k*y) (k*v1) (k*e1) - score alpha (k*y) (k*v2) (k*e2) =
      score alpha y v1 e1 - score alpha y v2 e2 := by
  rw [scale_shift alpha y v1 e1 k ha he1 hk,scale_shift alpha y v2 e2 k ha he2 hk]
  ring

noncomputable def twoPoint (alpha p a b v e : ℝ) :=
  p*score alpha a v e+(1-p)*score alpha b v e

noncomputable def tailLoss (alpha p a b v : ℝ) :=
  (p*max (v-a) 0+(1-p)*max (v-b) 0)/alpha-v

theorem two_point_reduction (alpha p a b v e : ℝ) (ha : 0 < alpha) (he : e < 0) :
    twoPoint alpha p a b v e =
      tailLoss alpha p a b v / (-e) + Real.log (-e)-1 := by
  unfold twoPoint score tailLoss
  field_simp [ha.ne',he.ne]
  ring

theorem tail_min (alpha p a b v : ℝ) (ha : 0 < alpha) (hp : alpha < p)
    (hp1 : p ≤ 1) (hab : a < b) :
    -a ≤ tailLoss alpha p a b v := by
  unfold tailLoss
  by_cases h : v ≤ a
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr (le_trans h hab.le))]
    simp
    linarith
  · have h' : a < v := lt_of_not_ge h
    rw [max_eq_left (sub_nonneg.mpr h'.le)]
    have A := mul_le_mul_of_nonneg_right hp.le (sub_nonneg.mpr h'.le)
    have B := mul_nonneg (by linarith : 0 ≤ 1-p) (le_max_right (v-b) 0)
    have C : v-a ≤ (p*(v-a)+(1-p)*max (v-b) 0)/alpha := by
      apply (le_div_iff₀ ha).2
      nlinarith
    linarith

theorem two_point_optimum (alpha p a b v e : ℝ) (ha : 0 < alpha) (hp : alpha < p)
    (hp1 : p ≤ 1) (hab : a < b) (han : a < 0) (he : e < 0) :
    twoPoint alpha p a b a a ≤ twoPoint alpha p a b v e := by
  have H := tail_min alpha p a b v ha hp hp1 hab
  rw [two_point_reduction alpha p a b a a ha han, two_point_reduction alpha p a b v e ha he]
  have T : tailLoss alpha p a b a = -a := by
    unfold tailLoss
    rw [sub_self,max_self,max_eq_right (sub_nonpos.mpr hab.le)]
    simp
  rw [T,div_self (neg_ne_zero.mpr han.ne)]
  have hpos : 0 < -e := neg_pos.mpr he
  have hratio : 0 < (-a)/(-e) := div_pos (neg_pos.mpr han) hpos
  have L := Real.log_le_sub_one_of_pos hratio
  rw [Real.log_div (neg_ne_zero.mpr han.ne) (neg_ne_zero.mpr he.ne)] at L
  have M := div_le_div_of_nonneg_right H hpos.le
  linarith

#print axioms indicator_equivalence
#print axioms scale_shift
#print axioms comparison_invariance
#print axioms two_point_reduction
#print axioms tail_min
#print axioms two_point_optimum
end LeanMathProofs.Range1501_1550.N1510
