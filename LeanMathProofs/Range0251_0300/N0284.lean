import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
/-!
# CSMC 2025 B2(c)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2025CSMC.html
X=(0,0), Y=(7,24), Z=(15,0). Let φ=∠WXY, so ∠WXZ=3φ and
∠YXZ=4φ. The latter is acute with cosine 7/25, so 0<φ<π/8.
W=(u,v) lies on YZ (v=45-3u, 7≤u≤15). Its ray direction makes
angle 3φ with the positive x-axis, hence u sin(3φ)=v cos(3φ).
All quantities refer to the actual interior angle (not an arbitrary
solution of a multiple-angle equation).
-/
namespace LeanMathProofs.Range0251_0300.N0284
open Real
theorem exact_coordinates (φ u v : ℝ)
    (hφ : 0<φ) (hφ' : φ<π/8)
    (hcos : cos (4*φ)=7/25)
    (_hu1 : 7≤u) (_hu2 : u≤15) (hline : v=45-3*u)
    (hdir : u*sin (3*φ)=v*cos (3*φ)) :
    u=81/8 ∧ v=117/8 := by
  have hp := Real.pi_pos
  have hc2pos : 0<cos (2*φ) := Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  have hcpos : 0<cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  have hc3pos : 0<cos (3*φ) := Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  have hspos : 0<sin φ := Real.sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have hc4 : 2*cos (2*φ)^2-1=7/25 := by
    rw [show 4*φ=2*(2*φ) by ring,Real.cos_two_mul] at hcos
    exact hcos
  have hf : (cos (2*φ)-4/5)*(cos (2*φ)+4/5)=0 := by nlinarith only [hc4]
  have hc2 : cos (2*φ)=4/5 := by rcases mul_eq_zero.mp hf with h|h <;> linarith
  rw [Real.cos_two_mul] at hc2
  have hcsq : cos φ^2=9/10 := by linarith
  have hssq : sin φ^2=1/10 := by linarith [Real.sin_sq_add_cos_sq φ,hcsq]
  have hfact : (cos φ-3*sin φ)*(cos φ+3*sin φ)=0 := by nlinarith only [hcsq,hssq]
  have hratio : cos φ=3*sin φ := by rcases mul_eq_zero.mp hfact with h|h <;> linarith
  have hcos3 : cos (3*φ)=3*cos φ/5 := by
    rw [Real.cos_three_mul]
    nlinarith only [congrArg (fun t : ℝ => t*cos φ) hcsq]
  have hsin3 : sin (3*φ)=13*sin φ/5 := by
    rw [Real.sin_three_mul]
    nlinarith only [congrArg (fun t : ℝ => t*sin φ) hssq]
  rw [hcos3,hsin3,hratio] at hdir
  have hcancel : sin φ*(13*u-9*v)=0 := by linear_combination 5*hdir
  have hslope := (mul_eq_zero.mp hcancel).resolve_left (ne_of_gt hspos)
  exact ⟨by linarith,by linarith⟩
#print axioms exact_coordinates
end LeanMathProofs.Range0251_0300.N0284
