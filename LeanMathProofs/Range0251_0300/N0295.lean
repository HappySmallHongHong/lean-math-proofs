import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
namespace LeanMathProofs.Range0251_0300.N0295
-- A position of a unit cube and its hidden face. Faces 0,1 are x=0,4;
-- faces 2,3 are y=0,4; faces 4,5 are z=0,4.
abbrev Position := Fin 5 × Fin 5 × Fin 5
abbrev Outcome := Position × Fin 6
def painted (p : Position) (f : Fin 6) : Bool :=
  match f.val with
  | 0 => decide (p.1.val=0)
  | 1 => decide (p.1.val=4)
  | 2 => decide (p.2.1.val=0)
  | 3 => decide (p.2.1.val=4)
  | 4 => decide (p.2.2.val=0)
  | _ => decide (p.2.2.val=4)
def favorable (o : Outcome) : Bool :=
  decide ((Finset.univ.filter (fun f : Fin 6 => painted o.1 f=true ∧ f≠o.2)).card=1)
def success : Finset Outcome := Finset.univ.filter (fun o => favorable o = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem count : success.card=342 := by decide +kernel
theorem probability : (success.card:ℚ)/(Fintype.card Outcome:ℚ)=57/125 := by
  rw [count]
  norm_num [Outcome,Position]
end LeanMathProofs.Range0251_0300.N0295
#print axioms LeanMathProofs.Range0251_0300.N0295.count
#print axioms LeanMathProofs.Range0251_0300.N0295.probability
