import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/-!
# CSMC 2022 A4
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2022/2022CSMC.html
Triangle ADC is right at D, AC=625 and AD=600. Let θ=∠DAC,
which is acute, so cos θ=600/625. Triangle ABC is right at B,
with ∠BAC=2θ. Its opposite side BC=625*sin(2θ).
The exact length is obtained by the double-angle identity.
-/
namespace LeanMathProofs.Range0251_0300.N0272
open Real
theorem length_BC (θ BC : ℝ) (hθ : 0<θ) (hθ' : θ<π/2)
    (hc : cos θ=600/625) (hBC : BC=625*sin (2*θ)) : BC=336 := by
  have hs := Real.sin_sq_add_cos_sq θ
  rw [hc] at hs
  have hsp : 0<sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hf : (sin θ-7/25)*(sin θ+7/25)=0 := by nlinarith only [hs]
  have hs' : sin θ=7/25 := by rcases mul_eq_zero.mp hf with h|h <;> linarith
  rw [Real.sin_two_mul,hs',hc] at hBC
  norm_num at hBC
  exact hBC
#print axioms length_BC
end LeanMathProofs.Range0251_0300.N0272
