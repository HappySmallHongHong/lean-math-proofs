import Mathlib.Tactic
/-! Andy Liu, Heaven and Earth, Mathematics Competitions 25(2) (2012),
Earthly P16 pp11–12, https://www.wfnmc.org/Journal%202012%202.pdf#page=15 . -/
namespace LeanMathProofs.Range1001_1050.N1012
abbrev State := ℕ×ℕ×ℕ
def moveA (s t : State) : Prop := t.2.1=3*s.2.1 ∧ t.2.2=3*s.2.2 ∧ t.1+t.2.1+t.2.2=s.1+s.2.1+s.2.2
def moveB (s t : State) : Prop := t.1=3*s.1 ∧ t.2.2=3*s.2.2 ∧ t.1+t.2.1+t.2.2=s.1+s.2.1+s.2.2
def moveC (s t : State) : Prop := t.1=3*s.1 ∧ t.2.1=3*s.2.1 ∧ t.1+t.2.1+t.2.2=s.1+s.2.1+s.2.2
theorem classification (s t u : State) (hA:moveA s t) (hB:moveB t u) (hC:moveC u (27,27,27)) :
    s=(55,19,7) ∧ t=(3,57,21) ∧ u=(9,9,63) := by
  rcases s with ⟨a,b,c⟩
  rcases t with ⟨d,e,f⟩
  rcases u with ⟨g,i,j⟩
  simp [moveA,moveB,moveC] at *
  omega
theorem attained : moveA (55,19,7) (3,57,21) ∧ moveB (3,57,21) (9,9,63) ∧ moveC (9,9,63) (27,27,27) := by
  unfold moveA moveB moveC
  decide
#print axioms classification
#print axioms attained
end LeanMathProofs.Range1001_1050.N1012
