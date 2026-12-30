import Mathlib

/- FreyDueckTwoExemplars — Frey Dueck Science2007 p973 responsibility/availability formulas and exemplar consistency
Two-item symmetric similarity, first message formula from zero availability, all consistent exemplar assignments and strict switch/tie in exact objective.
https://people.csail.mit.edu/kjhsiao/Frey2007.pdf -/
namespace LeanMathProofs.Range1901_1950.N1943
def r (p q s : ℝ) : ℝ × ℝ × ℝ × ℝ := (p-s,s-p,s-q,q-s)
def a (p q s : ℝ) : ℝ × ℝ × ℝ × ℝ := (max 0 (s-q),min 0 (q-s),min 0 (p-s),max 0 (s-p))
def scores (p q s : ℝ) : Fin 3 → ℝ := ![p+s,p+q,q+s]
theorem first_messages (p q s : ℝ) :
    r p q s=(p-s,s-p,s-q,q-s) ∧
    a p q s=(max 0 (r p q s).2.2.1,min 0 (r p q s).2.2.2,
      min 0 (r p q s).1,max 0 (r p q s).2.1) := by exact ⟨rfl,rfl⟩
theorem unique_both (p q s : ℝ) (hp : q < p) (hs : s < q) :
    scores p q s 0 < scores p q s 1 ∧ scores p q s 2 < scores p q s 1 := by
  change p+s < p+q ∧ q+s < p+q
  constructor <;> linarith
theorem unique_first (p q s : ℝ) (hp : q < p) (hs : q < s) :
    scores p q s 1 < scores p q s 0 ∧ scores p q s 2 < scores p q s 0 := by
  change p+q < p+s ∧ q+s < p+s
  constructor <;> linarith
theorem tie (p q : ℝ) : scores p q q 0=scores p q q 1 := rfl
def valid (i j : Fin 2) := (i=1 → j=1) ∧ (j=0 → i=0)
theorem actual_assignments : ∀ i j : Fin 2, valid i j ↔ (i=0 ∧ j=0) ∨ (i=0 ∧ j=1) ∨ (i=1 ∧ j=1) := by
  unfold valid
  decide
def sim (p q s : ℝ) (i j : Fin 2) : ℝ := if i=j then if i=0 then p else q else s
theorem objective (p q s : ℝ) :
    sim p q s 0 0+sim p q s 1 0=scores p q s 0 ∧
    sim p q s 0 0+sim p q s 1 1=scores p q s 1 ∧
    sim p q s 0 1+sim p q s 1 1=scores p q s 2 := by
  change p+s=p+s ∧ p+q=p+q ∧ s+q=q+s
  exact ⟨rfl,rfl,add_comm s q⟩
#print axioms actual_assignments
#print axioms objective
#print axioms first_messages
#print axioms unique_both
#print axioms unique_first
#print axioms tie
end LeanMathProofs.Range1901_1950.N1943
