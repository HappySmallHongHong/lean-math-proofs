import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! HMMT Nov 2024 Guts Q16.
    Primary: https://hmmt-archive.s3.amazonaws.com/tournaments/2024/nov/guts/problems.pdf#page=4
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2024/nov/guts/solutions.pdf#page=7
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1751_1800.N1780
open BigOperators

def term (i:ℕ) : ℚ := (5050-((i:ℚ)*(i+1)/2))/((i:ℚ)*(i+1)/2)
theorem term_tel (i : ℕ) (hi : 0 < i) : term i = 10100 * (1 / (i : ℚ) - 1 / ((i : ℚ) + 1)) - 1 := by
  unfold term
  have hh : (i : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hi)
  have hp : (i : ℚ)+1 ≠ 0 := by positivity
  field_simp [hh,hp]
  ring
theorem telescope (n:ℕ) : (∑ j∈Finset.range n,term (j+1))=10100*(1-1/((n:ℚ)+1))-n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ,ih,term_tel (n+1) (by omega)]; push_cast; ring
theorem answer : (∑ j∈Finset.range 99,term (j+1))=9900 := by rw [telescope]; norm_num
#print axioms term_tel
#print axioms telescope
#print axioms answer

end LeanMathProofs.Range1751_1800.N1780
