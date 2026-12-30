import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! HMMT Nov 2024 Guts Q17.
    Primary: https://hmmt-archive.s3.amazonaws.com/tournaments/2024/nov/guts/problems.pdf#page=4
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2024/nov/guts/solutions.pdf#page=8
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1751_1800.N1781
open BigOperators

def bit (m c:ℕ) : Bool := m.testBit c
def cover (m:ℕ) : Bool := bit m 0 && (bit m 0 || bit m 1) && (bit m 1 || bit m 2) && (bit m 2 || bit m 3) && bit m 3
def join (m n:ℕ) : Bool := cover (m ||| n)
def subtotal (a:ℕ) : ℕ := if cover a then ((List.range 16).flatMap fun b=> if join a b then (List.range 16).flatMap (fun c=> if join b c then (List.range 16).filter (fun d=>cover d && join c d) else []) else []).length else 0
def touches (m:ℕ) (j:Fin 5) : Prop := ∃ c:Fin 4, m.testBit c.val=true ∧ (j.val=c.val ∨ j.val=c.val+1)
instance (m:ℕ) (j:Fin 5) : Decidable (touches m j) := by unfold touches; infer_instance
theorem cover_spec : ∀ m:Fin 16,cover m.val=true ↔ ∀ j:Fin 5,touches m.val j := by decide
theorem count : ((List.range 16).map subtotal).sum=1215 := by decide
#print axioms cover_spec
#print axioms count

end LeanMathProofs.Range1751_1800.N1781
