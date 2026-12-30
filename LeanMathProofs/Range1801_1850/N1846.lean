import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! Official HMMT 2025-nov-gutsQ16.
    Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2025/nov/guts/problems.pdf#page=4
    Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2025/nov/guts/solutions.pdf#page=9
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1801_1850.N1846
open BigOperators

open Polynomial
noncomputable def p : ℂ[X] := X^5-C 20*X+C 25
noncomputable def q (a b c d e:ℂ) : ℂ[X] := (X-C a)*(X-C b)*(X-C c)*(X-C d)*(X-C e)
theorem coefficients (a b c d e:ℂ) (h:∀ x:ℂ,(x-a)*(x-b)*(x-c)*(x-d)*(x-e)=x^5-20*x+25) :
    a*b*c*d*e= -25 ∧ b*c*d*e+a*c*d*e+a*b*d*e+a*b*c*e+a*b*c*d= -20 := by
  constructor
  · have h0:=h 0; linear_combination -h0
  · have h1:=h 1;have h2:=h (-1);have h3:=h 2;have h4:=h (-2);have h5:=h 3;have h6:=h (-3)
    linear_combination (3/4:ℂ)*(h1-h2)-(3/20:ℂ)*(h3-h4)+(1/60:ℂ)*(h5-h6)
theorem answer (a b c d e:ℂ) (h:∀ x:ℂ,(x-a)*(x-b)*(x-c)*(x-d)*(x-e)=x^5-20*x+25) : a^4+b^4+c^4+d^4+e^4=80 := by
  rcases coefficients a b c d e h with ⟨hp,hs⟩
  have ha:a^5-20*a+25=0:=by have hh:=h a; simp at hh; exact hh.symm
  have hb:b^5-20*b+25=0:=by have hh:=h b; simp at hh; exact hh.symm
  have hc:c^5-20*c+25=0:=by have hh:=h c; simp at hh; exact hh.symm
  have hd:d^5-20*d+25=0:=by have hh:=h d; simp at hh; exact hh.symm
  have he:e^5-20*e+25=0:=by have hh:=h e; simp at hh; exact hh.symm
  have hz:(a*b*c*d*e)*(a^4+b^4+c^4+d^4+e^4-100) = -25*(b*c*d*e+a*c*d*e+a*b*d*e+a*b*c*e+a*b*c*d) := by
    linear_combination (b*c*d*e)*ha+(a*c*d*e)*hb+(a*b*d*e)*hc+(a*b*c*e)*hd+(a*b*c*d)*he
  rw [hp,hs] at hz
  linear_combination hz/(-25:ℂ)
#print axioms coefficients
#print axioms answer

end LeanMathProofs.Range1801_1850.N1846
