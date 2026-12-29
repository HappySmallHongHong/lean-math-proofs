import Mathlib.Tactic
/-! Montgomery (2001) dynamic vertex coloring: proper, and any
vertex of degree at least two sees at least two neighbor colors.
The standard C5 plus one chord nonmonotonicity example. -/
namespace LeanMathProofs.Range1351_1400.N1389
def Dynamic {n k : ℕ} (adj : Fin n → Fin n → Bool) (f : Fin n → Fin k) : Prop :=
  (∀ i j, adj i j=true → f i≠f j) ∧
  (∀ i, (∃ j l, j≠l ∧ adj i j=true ∧ adj i l=true) →
    ∃ j l, adj i j=true ∧ adj i l=true ∧ f j≠f l)
def cycle (i j : Fin 5) := decide (i+1=j ∨ j+1=i)
def chord (i j : Fin 5) := cycle i j || decide ((i=0 ∧ j=2) ∨ (i=2 ∧ j=0))

theorem cycle_injective {k : ℕ} {f : Fin 5 → Fin k} (h : Dynamic cycle f) :
    Function.Injective f := by
  have nbr (i j : Fin 5) (hj : cycle i j=true) : j=i+1 ∨ j=i-1 := by
    fin_cases i <;> fin_cases j <;> revert hj <;> decide
  have neq2 (i : Fin 5) : f (i-1)≠f (i+1) := by
    have hh : (i-1)≠(i+1) ∧ cycle i (i-1)=true ∧ cycle i (i+1)=true := by
      fin_cases i <;> decide
    obtain ⟨j,l,hj,hl,hn⟩ := h.2 i ⟨i-1,i+1,hh⟩
    rcases nbr i j hj with hj'|hj' <;> rcases nbr i l hl with hl'|hl'
    all_goals rw [hj',hl'] at hn
    · exact False.elim (hn rfl)
    · exact Ne.symm hn
    · exact hn
    · exact False.elim (hn rfl)
  intro i j he
  by_contra hn
  have rel : cycle i j=true ∨ ∃ c : Fin 5, (i=c-1 ∧ j=c+1) ∨ (i=c+1 ∧ j=c-1) := by
    fin_cases i <;> fin_cases j <;> simp_all [cycle] <;> decide
  rcases rel with hadj|⟨c,hc|hc⟩
  · exact h.1 i j hadj he
  · rw [hc.1,hc.2] at he
    exact neq2 c he
  · rw [hc.1,hc.2] at he
    exact neq2 c he.symm

theorem cycle_requires_five {k : ℕ} {f : Fin 5 → Fin k} (h : Dynamic cycle f) : 5≤k := by
  simpa using Fintype.card_le_of_injective f (cycle_injective h)

theorem chord_four : Dynamic chord (![0,1,2,1,3] : Fin 5→Fin 4) := by
  unfold Dynamic
  decide
theorem cycle_five : Dynamic cycle (fun i:Fin 5=>i) := by
  unfold Dynamic
  decide
#print axioms cycle_injective
#print axioms cycle_requires_five
#print axioms chord_four
#print axioms cycle_five
end LeanMathProofs.Range1351_1400.N1389
