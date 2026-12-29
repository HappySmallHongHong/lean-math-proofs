import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! Ren, Ighachane and Sababheh (2026), Theorem 2.2 main general bound, DOI 10.1186/s13660-026-03494-9.
https://link.springer.com/article/10.1186/s13660-026-03494-9 -/
namespace LeanMathProofs.Range0301_0350.N0318
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem solution (x y : E) (m j : ℕ) (hm : 0<m) (_hj : j<m) (t : ℝ)
    (htl : (j:ℝ)/m≤t) (hth : t≤((j:ℝ)+1)/m) :
    (1-t)*‖x‖+t*‖y‖ ≤ ‖(1-t) • x+t • y‖+
      ((m:ℝ)*t-j)*((1-((j:ℝ)+1)/m)*‖x‖+((j:ℝ)+1)/m*‖y‖+‖(((j:ℝ)+1)/m) • x+(1-((j:ℝ)+1)/m) • y‖)+
      (((j:ℝ)+1)-m*t)*((1-(j:ℝ)/m)*‖x‖+(j:ℝ)/m*‖y‖+‖((j:ℝ)/m) • x+(1-(j:ℝ)/m) • y‖) - ‖x+y‖ := by
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  let u := ((j:ℝ)+1)/m
  let l := (j:ℝ)/m
  let w := (m:ℝ)*t-j
  let v := ((j:ℝ)+1)-m*t
  have hw : 0≤w := by
    have h := (div_le_iff₀ hm').1 htl
    dsimp [w]
    nlinarith
  have hv : 0≤v := by
    have h := (le_div_iff₀ hm').1 hth
    dsimp [v]
    nlinarith
  have hwv : w+v=1 := by dsimp [w,v]; ring
  have he : w*u+v*l=t := by dsimp [w,v,u,l]; field_simp [hm'.ne']; ring
  have hlin : w*(1-u)+v*(1-l)=1-t := by nlinarith only [hwv,he]
  have hvec : w • (u • x+(1-u) • y)+v • (l • x+(1-l) • y)=t • x+(1-t) • y := by
    rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
    calc
      _ = (w*u+v*l) • x+(w*(1-u)+v*(1-l)) • y := by rw [add_smul,add_smul]; abel
      _ = _ := by rw [hlin,he]
  have hnorm := norm_add_le (w • (u • x+(1-u) • y)) (v • (l • x+(1-l) • y))
  rw [hvec,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hw,abs_of_nonneg hv] at hnorm
  have hvec2 : (1-t) • x+t • y+(t • x+(1-t) • y)=x+y := by
    calc
      _ = ((1-t)+t) • x+(t+(1-t)) • y := by rw [add_smul,add_smul]; abel
      _ = _ := by ring_nf; simp
  have htri := norm_add_le ((1-t) • x+t • y) (t • x+(1-t) • y)
  rw [hvec2] at htri
  change _ ≤ ‖(1-t) • x+t • y‖+w*((1-u)*‖x‖+u*‖y‖+‖u • x+(1-u) • y‖)+
    v*((1-l)*‖x‖+l*‖y‖+‖l • x+(1-l) • y‖)-‖x+y‖
  have horig : w*((1-u)*‖x‖+u*‖y‖)+v*((1-l)*‖x‖+l*‖y‖)=(1-t)*‖x‖+t*‖y‖ := by
    calc
      _ = (w*(1-u)+v*(1-l))*‖x‖+(w*u+v*l)*‖y‖ := by ring
      _ = _ := by rw [hlin,he]
  nlinarith only [hnorm,htri,horig]
#print axioms solution
end LeanMathProofs.Range0301_0350.N0318
