import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mathematical Reflections 2026, Issue 3, J733
Source: https://www.awesomemath.org/wp-pdf-files/math-reflections/mr-2026-03/mr_3_2026_problems.pdf
Solve the system in real numbers.
-/
namespace LeanMathProofs.Range0051_0100.N0064

theorem mr2026_j733 (x y z : ℝ) :
    (x * (x^2 + 1) + y = 5 ∧
      y^3 + 3*x*y*(x+y) + z = 60 ∧
      z^3 + 3*z*(x+y+z)*(x+y) = -63) ↔
    x = 1 ∧ y = 3 ∧ z = -3 := by
  constructor
  · rintro ⟨h1,h2,h3⟩
    have ht : (x+y+z)^3+(x+y+z)=2 := by nlinarith
    have htprod : (x+y+z-1)*((x+y+z)^2+(x+y+z)+2)=0 := by
      nlinarith [ht]
    have htcoef : 0 < (x+y+z)^2+(x+y+z)+2 := by
      nlinarith [sq_nonneg (2*(x+y+z)+1)]
    have ht1 : x+y+z=1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp htprod).resolve_right (ne_of_gt htcoef))
    have htel : (x+y+z)^3-(x+y)^3 = -63 := by nlinarith [h3]
    rw [ht1] at htel
    have hs3 : (x+y)^3=(4:ℝ)^3 := by nlinarith
    have hinj : Function.Injective (fun u : ℝ => u^3) :=
      (by exact ⟨1, rfl⟩ : Odd (3:ℕ)).pow_injective
    have hs4 : x+y=4 := hinj hs3
    have hfirst : x^3+(x+y)=5 := by nlinarith
    have hx3 : x^3=(1:ℝ)^3 := by nlinarith [hs4]
    have hx : x=1 := hinj hx3
    exact ⟨hx,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num

#print axioms mr2026_j733
end LeanMathProofs.Range0051_0100.N0064
