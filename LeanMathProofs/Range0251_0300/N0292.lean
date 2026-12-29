import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
namespace LeanMathProofs.Range0251_0300.N0292
def good (p : Equiv.Perm (Fin 5)) : Prop :=
  (∀ i, p i≠i) ∧ ((Finset.univ.filter (fun i => p i < i)).card = 2)
def accepted : Finset (Equiv.Perm (Fin 5)) :=
  Finset.univ.filter (fun p => (Finset.univ.filter (fun i => p i=i)).card=0 ∧
      (Finset.univ.filter (fun i => p i<i)).card=2)
theorem good_iff (p : Equiv.Perm (Fin 5)) : p∈accepted ↔ good p := by
  simp [accepted,good,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem count : accepted.card=21 := by decide +kernel
end LeanMathProofs.Range0251_0300.N0292
#print axioms LeanMathProofs.Range0251_0300.N0292.good_iff
#print axioms LeanMathProofs.Range0251_0300.N0292.count
