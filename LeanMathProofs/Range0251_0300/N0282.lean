import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# CSMC 2025 A5
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2025CSMC.html
A unit-radius sector of angle θ degrees makes a cone of radius r=θ/360
and slant height 1. The sector of twice the angle gives radius 2r.
Both cone heights are positive since 0<θ<180. The equations for the
heights are Pythagorean, and equality of volumes cancels the common
positive factor π/3. The answer is θ=360√(5/21) degrees.
-/
namespace LeanMathProofs.Range0251_0300.N0282
def Config (θ h k : ℝ) : Prop :=
  0<θ ∧ θ<180 ∧ 0<h ∧ 0<k ∧
  (θ/360)^2+h^2=1 ∧ (2*(θ/360))^2+k^2=1 ∧
  (θ/360)^2*h=(2*(θ/360))^2*k

theorem angle_iff (θ : ℝ) :
    (∃ h k, Config θ h k) ↔ θ=360*Real.sqrt (5/21) := by
  have hs : (Real.sqrt (5/21:ℝ))^2=5/21 := Real.sq_sqrt (by norm_num)
  have hsp : 0<Real.sqrt (5/21:ℝ) := Real.sqrt_pos.2 (by norm_num)
  constructor
  · rintro ⟨h,k,hθ,hθ',hh,hk,h1,h2,hv⟩
    have hfactor : (θ/360)^2*(h-4*k)=0 := by nlinarith only [hv]
    have hpos : 0<(θ/360)^2 := by positivity
    have he : h=4*k := sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left (ne_of_gt hpos))
    rw [he] at h1
    have hθsq : θ^2=360^2*(5/21) := by nlinarith only [h1,h2]
    have hf : (θ-360*Real.sqrt (5/21))*(θ+360*Real.sqrt (5/21))=0 := by
      nlinarith only [hθsq,hs]
    rcases mul_eq_zero.mp hf with hf | hf <;> linarith
  · rintro rfl
    have ht : Real.sqrt (5/21:ℝ)<1/2 := by nlinarith only [hs,hsp]
    have hs1 : (Real.sqrt (1/21:ℝ))^2=1/21 := Real.sq_sqrt (by norm_num)
    have hp1 : 0<Real.sqrt (1/21:ℝ) := Real.sqrt_pos.2 (by norm_num)
    refine ⟨4*Real.sqrt (1/21),Real.sqrt (1/21),by positivity,by linarith,
      by positivity,hp1,?_,?_,?_⟩
    · nlinarith only [hs,hs1]
    · nlinarith only [hs,hs1]
    · ring
#print axioms angle_iff
end LeanMathProofs.Range0251_0300.N0282
