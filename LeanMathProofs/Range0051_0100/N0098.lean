import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-!
# Crux Mathematicorum 5189, Daniel Sitaru, Vol. 52(9), p.456 (2026).
Source: https://cms.math.ca/wp-content/uploads/2026/12/Wholeissue_52_9_v2.pdf
Solve 1/(1+√2 sin x)+1/(1+√2 cos x)=2 on (-π/4,π/4).
The original strict domain is built into the theorem, ensuring nonzero
denominators. Reduce the equation to an exact sine value using the
unit circle identity and the addition formula.
-/
namespace LeanMathProofs.Range0051_0100.N0098
open Real
theorem solution_iff (x : ℝ) (hl : -(π/4)<x) (hu : x<π/4) :
    1/(1+√2*sin x)+1/(1+√2*cos x)=2 ↔ x=-(π/12) := by
  have hp := Real.pi_pos
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hspos : 0<√(2:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hxl : -(π/2)≤x := by linarith
  have hxu : x≤π/2 := by linarith
  have hsin := Real.strictMonoOn_sin
    (show -(π/4) ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith,by linarith⟩)
    (show x ∈ Set.Icc (-(π/2)) (π/2) from ⟨hxl,hxu⟩) hl
  rw [Real.sin_neg,Real.sin_pi_div_four] at hsin
  have h₁ : 0<1+√2*sin x := by
    nlinarith [mul_pos hspos (sub_pos.mpr hsin)]
  have hcos : 0<cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  have h₂ : 0<1+√2*cos x := by nlinarith [mul_pos hspos hcos]
  let a := √2*sin x
  let b := √2*cos x
  have hab : a^2+b^2=2 := by
    dsimp [a,b]
    calc
      _ = (√(2:ℝ))^2*(sin x^2+cos x^2) := by ring
      _ = _ := by rw [hs,Real.sin_sq_add_cos_sq]; norm_num
  have hadd : a+b=2*sin (x+π/4) := by
    dsimp [a,b]
    rw [Real.sin_add,Real.sin_pi_div_four,Real.cos_pi_div_four]
    ring
  have habpos : 0<a+b := by
    rw [hadd]
    have hsi := Real.sin_pos_of_pos_of_lt_pi
      (show 0<x+π/4 by linarith) (show x+π/4<π by linarith)
    linarith
  have h₁' : 1+a≠0 := ne_of_gt h₁
  have h₂' : 1+b≠0 := ne_of_gt h₂
  change 1/(1+a)+1/(1+b)=2 ↔ _
  constructor
  · intro he
    field_simp [h₁',h₂'] at he
    have hf : (a+b-1)*(a+b+2)=0 := by nlinarith [hab,he]
    have hsum : a+b=1 := by rcases mul_eq_zero.mp hf with hf | hf <;> linarith
    have hsin' : sin (x+π/4)=sin (π/6) := by
      rw [Real.sin_pi_div_six]
      linarith
    have harg := Real.injOn_sin
      (show x+π/4 ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith,by linarith⟩)
      (show π/6 ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith,by linarith⟩)
      hsin'
    linarith
  · intro he
    have hsin' : sin (x+π/4)=1/2 := by
      rw [he,show -(π/12)+π/4=π/6 by ring,Real.sin_pi_div_six]
    have hsum : a+b=1 := by linarith
    have hsum_sq := congrArg (fun z : ℝ => z^2) hsum
    field_simp [h₁',h₂']
    nlinarith [hab,hsum,hsum_sq]
#print axioms solution_iff
end LeanMathProofs.Range0051_0100.N0098
