import Mathlib.Tactic
namespace LeanMathProofs.Range1201_1250.N1241
/-! CMS COMC 2001 B2. A legal move from n cards to m removes between one
and half the cards. A player who receives one card loses. Explicit losing
positions ≤52 are 1,3,7,15,31, from which no allowed move enters another
losing position; every other position admits a legal move to a losing one. -/
def bad (n : Fin 53) : Prop := n.val=1 ∨ n.val=3 ∨ n.val=7 ∨ n.val=15 ∨ n.val=31
def legal (n m : Fin 53) : Prop := m.val<n.val ∧ n.val≤2*m.val
instance (n : Fin 53) : Decidable (bad n) := by unfold bad; infer_instance
instance (n m : Fin 53) : Decidable (legal n m) := by unfold legal; infer_instance
theorem bad_moves : ∀ n m : Fin 53, bad n → legal n m → ¬bad m := by decide
theorem good_moves : ∀ n : Fin 53, 1<n.val → ¬bad n → ∃ m : Fin 53, legal n m ∧ bad m := by decide
theorem starts :
    bad (7:Fin 53) ∧ ¬bad (52:Fin 53) ∧ legal (52:Fin 53) (31:Fin 53) ∧ bad (31:Fin 53) := by decide
/-- Certified game-theoretic outcomes: a winning state has a legal move
to a losing state; a losing state has only legal moves to winning states. -/
inductive Outcome : Fin 53 → Bool → Prop
  | win (n m) : legal n m → Outcome m false → Outcome n true
  | lose (n) : (∀ m, legal n m → Outcome m true) → Outcome n false

theorem strategy (n : Fin 53) (hn : 0<n.val) : Outcome n (if bad n then false else true) := by
  by_cases hb : bad n
  · rw [if_pos hb]
    apply Outcome.lose
    intro m hl
    have hmb : ¬ bad m := bad_moves n m hb hl
    have hmpos : 0<m.val := by unfold legal at hl; omega
    have hm := strategy m hmpos
    rw [if_neg hmb] at hm
    exact hm
  · rw [if_neg hb]
    have hn' : 1<n.val := by unfold bad at hb; omega
    obtain ⟨m,hl,hm⟩ := good_moves n hn' hb
    apply Outcome.win n m hl
    have hmpos : 0<m.val := by unfold legal at hl; omega
    have hm' := strategy m hmpos
    rw [if_pos hm] at hm'
    exact hm'
termination_by n.val
decreasing_by all_goals exact hl.1

theorem actual_outcomes : Outcome (7:Fin 53) false ∧ Outcome (52:Fin 53) true := by
  have h7 := strategy (7:Fin 53) (by decide)
  have h52 := strategy (52:Fin 53) (by decide)
  rw [if_pos starts.1] at h7
  rw [if_neg starts.2.1] at h52
  exact ⟨h7,h52⟩
#print axioms strategy
#print axioms actual_outcomes
#print axioms bad_moves
#print axioms good_moves
#print axioms starts
end LeanMathProofs.Range1201_1250.N1241
