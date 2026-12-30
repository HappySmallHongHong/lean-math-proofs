import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! HMMT Nov 2024 Guts Q15.
    Primary: https://hmmt-archive.s3.amazonaws.com/tournaments/2024/nov/guts/problems.pdf#page=3
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2024/nov/guts/solutions.pdf#page=7
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1751_1800.N1779
open BigOperators

def tri (n:ℕ) := n*(n+1)/2
def valid (n:ℕ) : Prop := 0<n ∧ tri (4*n) ∣ tri (2024*n)
instance (n:ℕ) : Decidable (valid n) := by unfold valid; infer_instance
theorem bounded : ∀ n:Fin 64,valid n.val ↔ n.val=1 ∨ n.val=25 ∨ n.val=63 := by decide
theorem first_three : (∀ n:ℕ,n≤63→(valid n ↔ n=1 ∨ n=25 ∨ n=63)) ∧ (1+25+63:ℕ)=89 := by
  refine ⟨?_,by decide⟩; intro n hn; exact bounded ⟨n,by omega⟩
#print axioms bounded
#print axioms first_three

end LeanMathProofs.Range1751_1800.N1779
