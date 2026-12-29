import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic
/- Jekl–Rebenda, DOI 10.3390/axioms15060389, §5 Corollary 4.
   Counterexample and repaired exponent range 0<s≤1. -/
namespace LeanMathProofs.Corrections.C0041
open Real
noncomputable def bound (c : ℝ) := 4/(sqrt (c^2+8)+c)

theorem root_spec {c : ℝ} (hc : 0≤c) : 0<bound c ∧ (bound c)^2+c*bound c=2 := by
  have h0 : 0<sqrt (c^2+8) := sqrt_pos.2 (by positivity)
  have hsq : (sqrt (c^2+8))^2=c^2+8 := sq_sqrt (by positivity)
  have hd : 0<sqrt (c^2+8)+c := by linarith
  have he : bound c=(sqrt (c^2+8)-c)/2 := by
    unfold bound
    apply (div_eq_iff hd.ne').2
    nlinarith
  refine ⟨div_pos (by norm_num) hd,?_⟩
  rw [he]
  nlinarith

theorem root_iff {c a : ℝ} (hc : 0≤c) (ha : 0≤a) : a<bound c ↔ a^2+c*a<2 := by
  have hb := root_spec hc
  have hn : 0<a+bound c+c := by linarith [hb.1]
  constructor
  · intro h
    nlinarith [mul_pos (sub_pos.mpr h) hn,hb.2]
  · intro h
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) hn.le,hb.2]

private theorem source_bound {C s : ℝ} (hC : 0<C) :
    bound (C^s)=8/(2*(sqrt (C^(2*s)+8)+C^s)) := by
  unfold bound
  rw [← rpow_natCast,←rpow_mul hC.le, mul_comm s]
  have hd : sqrt (C ^ (2 * s) + 8) + C ^ s ≠ 0 := by positivity
  field_simp [hd]; ring

theorem counterexample :
    let y : ℝ := 3/4
    let x := y-y^3/3
    let s : ℝ := 4
    0<y ∧ y<1 ∧ 0<x ∧ x<2/3 ∧ 1≤s ∧
      ¬ (x/y)^s < 8/(2*(sqrt ((1+y^2)^(2*s)+8)+(1+y^2)^s)) := by
  dsimp
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  have h := (root_iff (c := (25/16:ℝ)^4) (a := (13/16:ℝ)^4) (by positivity) (by positivity)).mp
  have hn : ¬ (13/16:ℝ)^4 < bound ((25/16:ℝ)^4) := by
    intro hr
    have hh := h hr
    norm_num at hh
  have hx : (3/4:ℝ)-(3/4)^3/3 = 39/64 := by norm_num
  rw [hx,show (39/64:ℝ)/(3/4)=13/16 by norm_num,show (1:ℝ)+(3/4)^2=25/16 by norm_num]
  rw [←source_bound (C:=25/16) (s:=4) (by norm_num)]
  simpa only [show (4:ℝ)=(4:ℕ) by norm_num,rpow_natCast] using hn

theorem corrected {x y s : ℝ} (hy : 0<y) (hy1 : y<1) (hx : x=y-y^3/3)
    (hs : 0<s) (hs1 : s≤1) :
    (x/y)^s < 8/(2*(sqrt ((1+y^2)^(2*s)+8)+(1+y^2)^s)) := by
  let A := x/y
  let C := 1+y^2
  let B := A*C
  have hAeq : A=1-y^2/3 := by unfold A; rw [hx]; field_simp [hy.ne']; ring
  have hC : 0<C := by dsimp [C]; positivity
  have hy2 : y^2<1 := by nlinarith [mul_pos (sub_pos.mpr hy1) (show 0<y+1 by linarith)]
  have hA : 0<A := by rw [hAeq]; linarith
  have hB : 1<B := by dsimp [B,C]; rw [hAeq]; nlinarith [mul_pos (sq_pos_of_pos hy) (show 0<2-y^2 by linarith)]
  have hg : A^2+B<2 := by dsimp [B,C]; rw [hAeq]; nlinarith [show 0<y^4 by positivity]
  have hB2 : B<2 := by nlinarith
  have H1 := rpow_lt_rpow (by positivity : 0≤A^2) (show A^2<2-B by linarith) hs
  have H2 := rpow_one_add_le_one_add_mul_self (s := 1-B) (by linarith) hs.le hs1
  have H3 := rpow_one_add_le_one_add_mul_self (s := B-1) (by linarith) hs.le hs1
  rw [show 1+(1-B)=2-B by ring] at H2
  rw [show 1+(B-1)=B by ring] at H3
  have hpower : (A^s)^2=(A^2)^s := by rw [← rpow_natCast,←rpow_mul hA.le, mul_comm s, rpow_mul hA.le, rpow_natCast]
  have hprod : B^s = A^s*C^s := mul_rpow hA.le hC.le
  have hquad : (A^s)^2+C^s*A^s<2 := by rw [hpower, mul_comm (C^s),←hprod]; linarith
  have ht := (root_iff (c := C^s) (a := A^s) (by positivity) (by positivity)).mpr hquad
  rw [source_bound hC] at ht
  exact ht

#print axioms root_spec
#print axioms root_iff
#print axioms counterexample
#print axioms corrected
end LeanMathProofs.Corrections.C0041
