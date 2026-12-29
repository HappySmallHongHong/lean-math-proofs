import Mathlib
namespace LeanMathProofs.Range1501_1550.N1503
inductive Move | A | B | AB deriving DecidableEq
def alice : List Move → ℕ
  | [] => 0
  | .A::l => 1+alice l
  | .AB::l => 1+alice l
  | .B::l => alice l
def bob : List Move → ℕ
  | [] => 0
  | .B::l => 1+bob l
  | .AB::l => 1+bob l
  | .A::l => bob l
def simple : List Move → Prop
  | [] => True
  | [_] => True
  | x::y::l => (x≠.A ∨ y≠.A) ∧ (x≠.B ∨ y≠.B) ∧ simple (y::l)
def cap : List Move → ℕ
  | .A::_ => 0
  | _ => 1
-- Strengthen invariant by preserving a one-unit initial allowance only
-- for a history beginning with an A move (orientation reversed below).
def allowance : List Move → ℕ
  | .A::_ => 1
  | _ => 0
theorem bound_aux (l : List Move) (h : simple l) : alice l ≤ 2*bob l+allowance l := by
  induction l with
  | nil => simp [alice,bob,allowance]
  | cons x l ih =>
    cases l with
    | nil => cases x <;> simp [alice,bob,allowance]
    | cons y l =>
      have hh : (x≠.A ∨ y≠.A) ∧ (x≠.B ∨ y≠.B) ∧ simple (y::l) := h
      have hi := ih hh.2.2
      cases x <;> cases y <;> simp [alice,bob,allowance] at hi ⊢ <;> try omega
      exact (hh.1.elim (fun h=>h rfl) (fun h=>h rfl)).elim
theorem protocol_move_bound (l : List Move) (h : simple l) : alice l ≤ 2*bob l+1 := by
  have ha := bound_aux l h
  have hb : allowance l ≤ 1 := by cases l with
    | nil => simp [allowance]
    | cons x l => cases x <;> simp [allowance]
  omega
#print axioms protocol_move_bound
#print axioms bound_aux
end LeanMathProofs.Range1501_1550.N1503
