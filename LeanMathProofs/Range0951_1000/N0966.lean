import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
/- Ni–Liu–Zhou, MIA28 (2025), Proposition 1 p330,
   https://files.ele-math.com/articles/mia-28-22.pdf#page=4.
   Exact Hilbert skew constant for a space with an orthogonal unit pair. -/
namespace LeanMathProofs.Range0951_1000.N0966
open scoped RealInnerProductSpace
open Set
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def values (a b:ℝ) : Set ℝ := {z | ∃ x y:E, ‖x‖=1 ∧ ‖y‖=1 ∧ z=(‖a • x+b • y‖+‖b • x-a • y‖)/2}
private theorem sumSq (a b:ℝ) (x y:E) (hx:‖x‖=1) (hy:‖y‖=1) :
    ‖a • x+b • y‖^2+‖b • x-a • y‖^2=2*(a^2+b^2) := by
  simp only [norm_add_sq_real,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hx,hy,mul_one]
  ring
theorem solution (a b:ℝ) (ha:0<a) (hb:0<b)
    (h:∃ x y:E,‖x‖=1 ∧ ‖y‖=1 ∧ inner (𝕜:=ℝ) x y=0) :
    IsGreatest (values (E:=E) a b) (Real.sqrt (a^2+b^2)) := by
  have hN:0≤a^2+b^2:=by positivity
  have hS:=Real.sq_sqrt hN
  constructor
  · obtain ⟨x,y,hx,hy,hxy⟩:=h
    have A:‖a • x+b • y‖^2=a^2+b^2:=by simp [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hx,hy,hxy]
    have B:‖b • x-a • y‖^2=a^2+b^2:=by
      simp [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hx,hy,hxy,add_comm]
    have A':‖a • x+b • y‖=Real.sqrt (a^2+b^2):=by rw [←A,Real.sqrt_sq (norm_nonneg _)]
    have B':‖b • x-a • y‖=Real.sqrt (a^2+b^2):=by rw [←B,Real.sqrt_sq (norm_nonneg _)]
    refine ⟨x,y,hx,hy,?_⟩
    rw [A',B'];ring
  · rintro z ⟨x,y,hx,hy,rfl⟩
    have H:=sumSq a b x y hx hy
    nlinarith [sq_nonneg (‖a • x+b • y‖-‖b • x-a • y‖),Real.sqrt_nonneg (a^2+b^2),norm_nonneg (a • x+b • y),norm_nonneg (b • x-a • y)]
#print axioms solution
end LeanMathProofs.Range0951_1000.N0966
