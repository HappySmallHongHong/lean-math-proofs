import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic
/- Jekl and Rebenda, DOI 10.3390/axioms15060389, §5 Corollary 3.
   Counterexample to the claimed range, and a corrected sufficient range. -/
namespace LeanMathProofs.Corrections.C0040
open Real
theorem counterexample :
    let y : ℝ := 3/4
    let x := y-y^3/3
    let sh := y
    let th := y/(1+y^2)
    let α : ℝ := 1
    let β : ℝ := 1
    let r : ℝ := 8
    let s : ℝ := 4
    0<x ∧ x<2/3 ∧ 0<y ∧ y<1 ∧ 0<α ∧ 0<β ∧ r≥2*s*β/α ∧
    s≥max (α/β) 1 ∧
    1<α/(α+β)*(x/sh)^r+β/(α+β)*(x/th)^s := by
  norm_num [show (8:ℝ) = (8:ℕ) by norm_num,show (4:ℝ) = (4:ℕ) by norm_num,Real.rpow_natCast]

theorem corrected {x y α β r s : ℝ} (hy : 0<y) (hy1 : y<1) (hx : x=y-y^3/3)
    (ha : 0<α) (hb : 0<β) (hs : 0<s) (hs1 : s≤1) (hs2 : s≤α/β) (hr : 2*s*β/α≤r) :
    α/(α+β)*(x/y)^r+β/(α+β)*(x/(y/(1+y^2)))^s<1 := by
  let A := x/y
  let B := x/(y/(1+y^2))
  let p := s*β/α
  have hAeq : A=1-y^2/3 := by unfold A; rw [hx]; field_simp [hy.ne']; ring
  have hBeq : B=(1-y^2/3)*(1+y^2) := by unfold B; rw [hx]; field_simp [hy.ne']; ring
  have hy2 : y^2<1 := by nlinarith
  have hA : 0<A := by rw [hAeq]; linarith
  have hA1 : A<1 := by rw [hAeq]; nlinarith
  have hB1 : 1<B := by rw [hBeq]; nlinarith [mul_pos (sq_pos_of_pos hy) (show 0<2-y^2 by linarith)]
  have hgap : A^2+B<2 := by rw [hAeq,hBeq]; nlinarith [show 0<y^4 by positivity]
  have hB2 : B<2 := by nlinarith
  have hp : 0<p := by dsimp [p]; positivity
  have hp1 : p≤1 := by
    have H := (le_div_iff₀ hb).mp hs2
    exact (div_le_iff₀ ha).mpr (by simpa using H)
  have hrr : 2*p≤r := by dsimp [p]; rw [show 2*(s*β/α)=2*s*β/α by ring]; exact hr
  have H1 := rpow_le_rpow_of_exponent_ge hA hA1.le hrr
  rw [rpow_mul hA.le,show A^(2:ℝ)=A^2 by norm_num] at H1
  have H2 := rpow_lt_rpow (by positivity : 0≤A^2) (show A^2<2-B by linarith) hp
  have H3 := rpow_one_add_le_one_add_mul_self (s := 1-B) (by linarith) hp.le hp1
  have H4 := rpow_one_add_le_one_add_mul_self (s := B-1) (by linarith) hs.le hs1
  rw [show 1+(1-B)=2-B by ring] at H3
  rw [show 1+(B-1)=B by ring] at H4
  have HA := (H1.trans_lt H2).trans_le H3
  have hAB : 0<α+β := by positivity
  have HL := mul_lt_mul_of_pos_left HA (div_pos ha hAB)
  have HR := mul_le_mul_of_nonneg_left H4 (div_nonneg hb.le hAB.le)
  have he : α/(α+β)*(1+p*(1-B))+β/(α+β)*(1+s*(B-1))=1 := by
    dsimp [p]
    field_simp [ha.ne',hAB.ne']
    ring
  change α/(α+β)*A^r+β/(α+β)*B^s<1
  linarith
#print axioms counterexample
#print axioms corrected
end LeanMathProofs.Corrections.C0040
