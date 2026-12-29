import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic
/- Yang–Zhang, JMI 18 (2024), Thm 2.1 p521
   https://files.ele-math.com/articles/jmi-18-28.pdf#page=3
   Normalized reverse Kantorovich-corrected Young gap. -/
namespace LeanMathProofs.Range0901_0950.N0922
noncomputable def G (a b t : ℝ) := (1-t)*a+t*b-(((b/a+1)^2/(4*(b/a)))⁻¹)^t*(a^(1-t)*b^t)
theorem solution (a b u v:ℝ) (ha:0<a) (hb:0<b) (hab:a≠b)
    (hu:0<u) (huv:u≤v) (hv:v<1/2) : u/v ≤ G a b u / G a b v := by
  let x:=b/a
  have hx:0<x:=div_pos hb ha
  have hxn:x≠1:=by intro H; apply hab; dsimp [x] at H; field_simp [ha.ne'] at H; linarith
  let k:ℝ:=4*x/(x+1)^2
  have hk:0<k:=by dsimp [k]; positivity
  have hk1:k<1:=by dsimp [k]; apply (div_lt_one (sq_pos_of_pos (by linarith :0<x+1))).mpr; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hxn)]
  let c:=k*x
  have hc:0<c:=mul_pos hk hx
  let J (t:ℝ):=1-t+t*x-c^t
  have E (t:ℝ):G a b t=a*J t:=by
    have K: ((x+1)^2/(4*x))⁻¹=k:=by dsimp [k]; field_simp [hx.ne',show x+1≠0 by linarith]
    have ba:b=a*x:=by dsimp [x]; field_simp [ha.ne']
    unfold G J
    change (1-t)*a+t*b-(((x+1)^2/(4*x))⁻¹)^t*(a^(1-t)*b^t)=_
    rw [K,ba,Real.mul_rpow ha.le hx.le,Real.mul_rpow hk.le hx.le]
    have A:a^(1-t)*a^t=a:=by rw [←Real.rpow_add ha,show 1-t+t=1 by ring,Real.rpow_one]
    have H:k^t*(a^(1-t)*(a^t*x^t))=a*k^t*x^t := by
      rw [←mul_assoc (a^(1-t)) (a^t) (x^t),A];ring
    rw [H];ring
  have hj:ConcaveOn ℝ Set.univ J:=by
    constructor
    · exact convex_univ
    intro s hs t ht p q hp hq hpq
    have H:=convexOn_exp.2 (Set.mem_univ (s*Real.log c)) (Set.mem_univ (t*Real.log c)) hp hq hpq
    simp only [smul_eq_mul] at H ⊢
    unfold J
    rw [Real.rpow_def_of_pos hc,Real.rpow_def_of_pos hc,Real.rpow_def_of_pos hc]
    rw [show Real.log c*(p*s+q*t)=p*(s*Real.log c)+q*(t*Real.log c) by ring]
    have H':p+q=1:=hpq
    rw [mul_comm (Real.log c) s,mul_comm (Real.log c) t]
    nlinarith [H]
  have h0:J 0=0:=by simp [J]
  have h1:J 1>0:=by dsimp [J,c]; simp only [Real.rpow_one]; nlinarith [mul_pos hx (sub_pos.mpr hk1)]
  have hv0:0<v:=hu.trans_le huv
  have P:=hj.2 (Set.mem_univ (1:ℝ)) (Set.mem_univ (0:ℝ)) hv0.le (by linarith :0≤1-v) (by ring :v+(1-v)=1)
  simp [smul_eq_mul,h0] at P
  have jv:0<J v:=lt_of_lt_of_le (mul_pos hv0 h1) P
  have hw:0≤u/v:=div_nonneg hu.le hv0.le
  have hw':u/v≤1:=(div_le_one hv0).mpr huv
  have H:=hj.2 (Set.mem_univ v) (Set.mem_univ (0:ℝ)) hw (sub_nonneg.mpr hw') (by ring :u/v+(1-u/v)=1)
  simp [smul_eq_mul,h0,div_mul_cancel₀ _ hv0.ne'] at H
  rw [E,E]
  apply (le_div_iff₀ (mul_pos ha jv)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left H ha.le]
#print axioms solution
end LeanMathProofs.Range0901_0950.N0922
