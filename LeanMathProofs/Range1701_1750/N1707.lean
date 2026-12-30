import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Digits

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
/-! HMMT Feb 2026, Algebra and Number Theory Round Q1.
    Primary problem: https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/algnt/problems.pdf#page=1
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/algnt/solutions.pdf#page=1
    Original formalization of the mathematical target. -/
namespace LeanMathProofs.Range1701_1750.N1707

theorem third_coordinate (m b x : ℝ) (hx : x ≠ 0) (h6 : m*6+b=6^2+2/6)
    (h7 : m*7+b=7^2+2/7) (h : m*x+b=x^2+2/x)
    (h6x : x≠6) (h7x : x≠7) : x= -1/21 := by
  have hs : m=272/21 := by linarith
  have hb : b= -869/21 := by rw [hs] at h6; linarith
  rw [hs,hb] at h
  field_simp [hx] at h
  have he : (x-6)*(x-7)*(21*x+1)=0 := by nlinarith
  rcases mul_eq_zero.mp he with hp|hp
  · rcases mul_eq_zero.mp hp with hu|hv
    · exact False.elim (h6x (sub_eq_zero.mp hu))
    · exact False.elim (h7x (sub_eq_zero.mp hv))
  · linarith
theorem attainable : ∃ m b x : ℝ, x≠0 ∧ m*6+b=6^2+2/6 ∧ m*7+b=7^2+2/7 ∧
    m*x+b=x^2+2/x ∧ x≠6 ∧ x≠7 ∧ x= -1/21 := by
  refine ⟨272/21,-869/21,-1/21,?_⟩
  norm_num
#print axioms third_coordinate
#print axioms attainable

end LeanMathProofs.Range1701_1750.N1707
