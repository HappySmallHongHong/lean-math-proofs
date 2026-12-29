import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! CEMC Hypatia 2005 Q2(c), no-repeat subtraction game.
Each turn removes one of 1..5 available toothpick counts, never
reusing a previously chosen count; the player who cannot move loses.
The recursion depth of 9 suffices since every move removes at least1. -/
namespace LeanMathProofs.Range1101_1150.N1136

def legalMoves (n : ℕ) (used : List ℕ) : List ℕ :=
  [1,2,3,4,5].filter (fun a => decide (a≤n ∧ a∉used))

def winning : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => false
  | fuel+1,n,used =>
      (legalMoves n used).any (fun a => !(winning fuel (n-a) (a::used)))

theorem legal_exact (n a : ℕ) (used : List ℕ) :
    a∈legalMoves n used ↔ 1≤a ∧ a≤5 ∧ a≤n ∧ a∉used := by
  simp [legalMoves]
  constructor
  · rintro ⟨ha,hn,hu⟩
    exact ⟨by omega,by omega,hn,hu⟩
  · rintro ⟨ha,hb,hn,hu⟩
    exact ⟨by omega,hn,hu⟩

theorem winning_iff_move (fuel n : ℕ) (used : List ℕ) :
    winning (fuel+1) n used=true ↔
      ∃ a∈legalMoves n used, winning fuel (n-a) (a::used)=false := by
  simp [winning]

theorem first_move_two_legal : 2∈legalMoves 9 [] := by decide

theorem opponent_loses_after_two : winning 7 7 [2]=false := by decide

def response (a : ℕ) : ℕ :=
  if a=1 then 4 else if a=3 then 4 else if a=4 then 3 else 1

theorem response_guarantees :
    ∀ a : Fin 6, a.val∈legalMoves 7 [2] →
    response a.val∈legalMoves (7-a.val) [a.val,2] ∧
    winning 5 (7-a.val-response a.val) [response a.val,a.val,2]=false := by decide

/-- Each explicit reply actually leaves no legal next move, so
the response certificate does not rely only on bounded recursion. -/
theorem response_terminal :
    ∀ a : Fin 6, a.val∈legalMoves 7 [2] →
      legalMoves (7-a.val-response a.val) [response a.val,a.val,2]=[] := by decide

#print axioms legal_exact
#print axioms winning_iff_move
#print axioms first_move_two_legal
#print axioms opponent_loses_after_two
#print axioms response_guarantees
#print axioms response_terminal
end LeanMathProofs.Range1101_1150.N1136
