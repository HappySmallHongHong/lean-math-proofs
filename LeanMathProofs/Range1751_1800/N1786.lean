import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! HMMT Nov 2024 Guts Q31.
    Primary: https://hmmt-archive.s3.amazonaws.com/tournaments/2024/nov/guts/problems.pdf#page=6
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2024/nov/guts/solutions.pdf#page=18
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1751_1800.N1786
open BigOperators

def valid (a b c:ℕ) : Prop := 0<a ∧ 0<b ∧ 0<c ∧ Nat.lcm a b%10=4 ∧ Nat.lcm b c%10=6 ∧ Nat.lcm c a%10=7
instance (a b c:ℕ) : Decidable (valid a b c) := by unfold valid; infer_instance
theorem witness : valid 19 6 3 ∧ (19+6+3:ℕ)=28 := by decide
theorem min_bound (a b c:ℕ) (h:valid a b c) : 28≤a+b+c := by
  by_contra! hh
  have A:a<28:=by omega
  have B:b<28:=by omega
  have C:c<28:=by omega
  have H : ∀ a b c:Fin 28, ¬(valid a.val b.val c.val ∧ a.val+b.val+c.val<28) := by decide
  exact H ⟨a,A⟩ ⟨b,B⟩ ⟨c,C⟩ ⟨h,hh⟩
#print axioms witness
#print axioms min_bound

end LeanMathProofs.Range1751_1800.N1786
