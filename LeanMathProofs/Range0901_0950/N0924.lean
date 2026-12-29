import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
/- Amini-Harandi–Rahimi–Rezaie, MIA 21 (2018), Theorem 1 p289
   https://files.ele-math.com/articles/mia-21-21.pdf#page=3
   Theta angular distance in real inner product spaces. -/
namespace LeanMathProofs.Range0901_0950.N0924
open scoped RealInnerProductSpace
private theorem aux {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v:E) (t:ℝ) (ht:t≤1/2) (hn:‖v‖≤‖u‖) :
    ‖u-v‖≤2*‖(1-t) • u-t • v‖ := by
  have H : ‖v‖^2≤‖u‖^2:=by nlinarith [norm_nonneg u,norm_nonneg v]
  have P:=mul_nonneg (show 0≤1-2*t by linarith) (sub_nonneg.mpr H)
  have Q:=mul_nonneg (sq_nonneg (1-2*t)) (sq_nonneg ‖u+v‖)
  have E:4*‖(1-t) • u-t • v‖^2-‖u-v‖^2=
      2*(1-2*t)*(‖u‖^2-‖v‖^2)+(1-2*t)^2*‖u+v‖^2 := by
    simp only [norm_sub_sq_real,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  nlinarith [norm_nonneg (u-v),norm_nonneg ((1-t) • u-t • v)]
private theorem ordered {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y:E) (a b:ℝ) (ha:0<a) (hb:0<b) (hab:b≤a) (hr:‖y‖/b≤‖x‖/a) :
    ‖a⁻¹ • x-b⁻¹ • y‖≤2*‖x-y‖/(a+b) := by
  let t:=b/(a+b)
  have hs:0<a+b:=add_pos ha hb
  have ht:t≤1/2:=(div_le_iff₀ hs).mpr (by linarith)
  have H:=aux (a⁻¹ • x) (b⁻¹ • y) t ht (by simpa [norm_smul,Real.norm_eq_abs,abs_of_pos ha,abs_of_pos hb,abs_inv,div_eq_inv_mul, mul_comm] using hr)
  have E:(1-t) • (a⁻¹ • x)-t • (b⁻¹ • y)=(a+b)⁻¹ • (x-y) := by
    rw [smul_smul,smul_smul,smul_sub]
    have A:(1-t)*a⁻¹=(a+b)⁻¹:=by dsimp [t];field_simp [ha.ne',hs.ne'];ring
    have B:t*b⁻¹=(a+b)⁻¹:=by dsimp [t];field_simp [hb.ne',hs.ne'];ring
    rw [A,B]
  rw [E,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hs] at H
  convert H using 1; ring
theorem solution {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ:ℝ→ℝ) (hp:∀ r>0,0<θ r) (hm:MonotoneOn θ (Set.Ioi 0))
    (hr:MonotoneOn (fun r=>r/θ r) (Set.Ioi 0)) (x y:E) (hx:x≠0) (hy:y≠0) :
    ‖(θ ‖x‖)⁻¹ • x-(θ ‖y‖)⁻¹ • y‖≤2*‖x-y‖/(θ ‖x‖+θ ‖y‖) := by
  have hx0:=norm_pos_iff.mpr hx
  have hy0:=norm_pos_iff.mpr hy
  rcases le_total ‖y‖ ‖x‖ with h|h
  · exact ordered x y _ _ (hp _ hx0) (hp _ hy0) (hm hy0 hx0 h) (hr hy0 hx0 h)
  · have H:=ordered y x _ _ (hp _ hy0) (hp _ hx0) (hm hx0 hy0 h) (hr hx0 hy0 h)
    rw [norm_sub_rev ( (θ ‖y‖)⁻¹ • y),norm_sub_rev y,add_comm (θ ‖y‖)] at H
    exact H
#print axioms solution
end LeanMathProofs.Range0901_0950.N0924
