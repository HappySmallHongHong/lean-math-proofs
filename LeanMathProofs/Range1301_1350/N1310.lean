import Mathlib.Tactic
/-! Three-point linkage map composition (Haldane 1919; Kosambi 1944).
The mathematical domain is recombination fractions in [0,1/2).
Not a genetic experiment prescription or empirical assertion. -/
namespace LeanMathProofs.Range1301_1350.N1310
noncomputable def haldane (x y : ℝ) := x+y-2*x*y
noncomputable def kosambi (x y : ℝ) := (x+y)/(1+4*x*y)

theorem difference {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    kosambi x y-haldane x y=2*x*y*(1-2*x)*(1-2*y)/(1+4*x*y) := by
  have h : 0<1+4*x*y := by positivity
  unfold haldane kosambi
  field_simp
  ring

theorem strict_order {x y : ℝ} (hx : 0<x) (hy : 0<y)
    (hx' : x<1/2) (hy' : y<1/2) : haldane x y<kosambi x y := by
  have h := difference hx.le hy.le
  have h₁ : 0<1-2*x := by linarith
  have h₂ : 0<1-2*y := by linarith
  have hp : 0<2*x*y*(1-2*x)*(1-2*y)/(1+4*x*y) := by positivity
  linarith

theorem closed {x y : ℝ} (hx : 0≤x) (hy : 0≤y)
    (hx' : x<1/2) (hy' : y<1/2) :
    0≤haldane x y ∧ haldane x y<1/2 ∧
    0≤kosambi x y ∧ kosambi x y<1/2 := by
  have h₁ : 0<1-2*x := by linarith
  have h₂ : 0<1-2*y := by linarith
  have h₃ : 0<1+4*x*y := by positivity
  unfold haldane kosambi
  refine ⟨?_,?_,by positivity,?_⟩
  · nlinarith [mul_nonneg hx h₂.le]
  · nlinarith [mul_pos h₁ h₂]
  · apply (div_lt_iff₀ h₃).2
    nlinarith [mul_pos h₁ h₂]

theorem witness : haldane (1/4) (1/4)=3/8 ∧ kosambi (1/4) (1/4)=2/5 := by
  norm_num [haldane,kosambi]
#print axioms difference
#print axioms strict_order
#print axioms closed
#print axioms witness
end LeanMathProofs.Range1301_1350.N1310
