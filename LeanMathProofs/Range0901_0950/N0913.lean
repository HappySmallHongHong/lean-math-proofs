import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic
/- Sababheh–Furuichi–Moradi, JMI 17 (2023) Lemma 2.1 pp352–353,
   https://files.ele-math.com/articles/jmi-17-24.pdf#page=4.
   Exponent dependence of the scalar weighted power ratio. -/
namespace LeanMathProofs.Range0901_0950.N0913
open Set
theorem solution (x t p q:ℝ) (hx:0<x) (ht:0≤t) (ht':t≤1) (hp:1≤p) (hpq:p≤q) :
    ((1-t)*x+t)^q/((1-t)*x^q+t) ≤ ((1-t)*x+t)^p/((1-t)*x^p+t) := by
  let a:ℝ:=(1-t)*x+t
  let b:ℝ:=(1-t)*x^p+t
  let c:ℝ:=(1-t)*x^q+t
  have P (u:ℝ) (hu:0<u):0<(1-t)*u+t:=by
    rcases eq_or_lt_of_le ht with h|h
    · simpa [←h] using hu
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') hu.le) h
  have ha:0<a:=P x hx
  have hb:0<b:=P _ (Real.rpow_pos_of_pos hx p)
  have hc:0<c:=P _ (Real.rpow_pos_of_pos hx q)
  have hab:a^p≤b:=by
    simpa [a,b,smul_eq_mul] using (convexOn_rpow hp).2 (show x∈Ici 0 from hx.le) (show (1:ℝ)∈Ici 0 by norm_num) (sub_nonneg.mpr ht') ht (by ring :1-t+t=1)
  have hpp:0<p:=by linarith
  let r:=q/p
  have hr:1≤r:=(le_div_iff₀ hpp).mpr (by simpa using hpq)
  have hr0:0≤r:=by linarith
  have e:p*r=q:=by dsimp [r];field_simp
  have hbc:b^r≤c:=by
    have H:=(convexOn_rpow hr).2 (show x^p∈Ici 0 from Real.rpow_nonneg hx.le _) (show (1:ℝ)∈Ici 0 by norm_num) (sub_nonneg.mpr ht') ht (by ring :1-t+t=1)
    simp only [smul_eq_mul,Real.one_rpow,mul_one,←Real.rpow_mul hx.le,e] at H
    exact H
  have hd:0<a^p/b:=div_pos (Real.rpow_pos_of_pos ha p) hb
  have hd':a^p/b≤1:=(div_le_one hb).mpr hab
  have C:(a^p/b)^r≤a^p/b:=by
    calc
      _ ≤ (a^p/b)^((1:ℝ)) := Real.rpow_le_rpow_of_exponent_ge hd hd' hr
      _ = _ := Real.rpow_one _
  rw [Real.div_rpow (Real.rpow_nonneg ha.le _) hb.le,←Real.rpow_mul ha.le,e] at C
  change a^q/c≤a^p/b
  exact (div_le_div_of_nonneg_left (Real.rpow_nonneg ha.le _) (Real.rpow_pos_of_pos hb r) hbc).trans C
#print axioms solution
end LeanMathProofs.Range0901_0950.N0913
