import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! Ren, Ighachane and Sababheh (2026), Theorem 2.1, DOI 10.1186/s13660-026-03494-9.
https://link.springer.com/article/10.1186/s13660-026-03494-9 -/
namespace LeanMathProofs.Range0301_0350.N0317
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem solution (x y : E) (m j : ℕ) (hm : 0<m) (hj : j<m) (t : ℝ)
    (htl : (j:ℝ)/m≤t) (hth : t≤((j:ℝ)+1)/m) :
    ‖(1-t) • x+t • y‖+
      ((m:ℝ)*t-j)*((1-((j:ℝ)+1)/m)*‖x‖+((j:ℝ)+1)/m*‖y‖-‖(1-((j:ℝ)+1)/m) • x+(((j:ℝ)+1)/m) • y‖)+
      (((j:ℝ)+1)-m*t)*((1-(j:ℝ)/m)*‖x‖+(j:ℝ)/m*‖y‖-‖(1-(j:ℝ)/m) • x+((j:ℝ)/m) • y‖)
      ≤ (1-t)*‖x‖+t*‖y‖ := by
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  let u := ((j:ℝ)+1)/m
  let l := (j:ℝ)/m
  let w := (m:ℝ)*t-j
  let v := ((j:ℝ)+1)-m*t
  have hu : 0≤u := by dsimp [u]; positivity
  have hl : 0≤l := by dsimp [l]; positivity
  have hu1 : u≤1 := by
    apply (div_le_one hm').2
    exact_mod_cast (show j+1≤m by omega)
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
  have hvec : w • ((1-u) • x+u • y)+v • ((1-l) • x+l • y)=(1-t) • x+t • y := by
    rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
    calc
      _ = (w*(1-u)+v*(1-l)) • x+(w*u+v*l) • y := by rw [add_smul,add_smul]; abel
      _ = _ := by rw [hlin,he]
  have hnorm := norm_add_le (w • ((1-u) • x+u • y)) (v • ((1-l) • x+l • y))
  rw [hvec,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hw,abs_of_nonneg hv] at hnorm
  change ‖(1-t) • x+t • y‖+w*((1-u)*‖x‖+u*‖y‖-‖(1-u) • x+u • y‖)+
    v*((1-l)*‖x‖+l*‖y‖-‖(1-l) • x+l • y‖) ≤ _
  have horig : w*((1-u)*‖x‖+u*‖y‖)+v*((1-l)*‖x‖+l*‖y‖)=(1-t)*‖x‖+t*‖y‖ := by
    calc
      _ = (w*(1-u)+v*(1-l))*‖x‖+(w*u+v*l)*‖y‖ := by ring
      _ = _ := by rw [hlin,he]
  nlinarith only [hnorm,horig]
#print axioms solution
end LeanMathProofs.Range0301_0350.N0317
