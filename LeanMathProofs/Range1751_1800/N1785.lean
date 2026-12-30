import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! HMMT Nov 2024 Guts Q30.
    Primary: https://hmmt-archive.s3.amazonaws.com/tournaments/2024/nov/guts/problems.pdf#page=6
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2024/nov/guts/solutions.pdf#page=17
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1751_1800.N1785
open BigOperators

def rows : List ℕ := [0,1,2,4,5,8,9,10]
def compatible (a b:ℕ) : Bool := decide ((a &&& b)=0 ∧ ((a <<< 1) &&& b)=0 ∧ ((a >>> 1) &&& b)=0)
def nbits (a:ℕ) : ℕ := ((List.range 4).filter (fun c=>a.testBit c)).length
def subtotal (a:ℕ) : ℕ := (rows.flatMap fun b=>if compatible a b then rows.flatMap (fun c=>if compatible b c then rows.filter (fun d=>compatible c d && decide (nbits a+nbits b+nbits c+nbits d=4)) else []) else []).length
theorem row_spec : ∀ m:Fin 16,m.val∈rows ↔ ∀ i j:Fin 4,m.val.testBit i.val=true→m.val.testBit j.val=true→i.val+1≠j.val := by decide
theorem neighbor_spec : ∀ a b:Fin 16, compatible a.val b.val=true ↔ ∀ i j:Fin 4,a.val.testBit i.val=true→b.val.testBit j.val=true→(i.val + 1 < j.val ∨ j.val + 1 < i.val) := by decide
theorem count : (rows.map subtotal).sum=79 := by decide
#print axioms row_spec
#print axioms neighbor_spec
#print axioms count

end LeanMathProofs.Range1751_1800.N1785
