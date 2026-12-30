import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! HMMT Feb 2025 Guts Q17.
    Primary: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/feb/guts/problems.pdf#page=3
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/feb/guts/solutions.pdf#page=8
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1751_1800.N1771
open BigOperators

theorem ratio (A B C g r : ℝ)
 (h1:A+B+C+g=1) (h2:4*A+2*B+C+g*r=2)
 (h3:9*A+3*B+C+g*r^2=3) (h4:16*A+4*B+C+g*r^3=14)
 (h5:25*A+5*B+C+g*r^4=16) : g≠0 ∧ r= -19/10 := by
  have p : g*(r-1)^3=10 := by linear_combination h4-3*h3+3*h2-h1
  have q : g*r*(r-1)^3= -19 := by linear_combination h5-3*h4+3*h3-h2
  constructor
  · intro hz; rw [hz,zero_mul] at p; norm_num at p
  · have e : 10*r= -19 := by linear_combination q-r*p
    linarith
#print axioms ratio

end LeanMathProofs.Range1751_1800.N1771
