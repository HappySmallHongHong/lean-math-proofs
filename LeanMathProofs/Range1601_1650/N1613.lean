import Mathlib
namespace LeanMathProofs.Range1601_1650.N1613
/- Cuypers, EJGTA 2026, p.478, parallel edges in 1-line and
ordinary line multigraph reductions, endpoint pairs explicitly given. -/
variable {V E : Type*} [DecidableEq V]
def oneAdj (ends : E → Finset V) (e f : E) : Prop :=
  (ends e ∩ ends f).card = 1
def manyAdj (ends : E → Finset V) (e f : E) : Prop :=
  e ≠ f ∧ (ends e ∩ ends f).Nonempty
def closedAdj (ends : E → Finset V) (e f : E) : Prop :=
  e = f ∨ manyAdj ends e f

theorem parallel_open_twins (ends : E → Finset V) (e f : E)
    (h : ends e = ends f) (hc : (ends e).card = 2) :
    ¬ oneAdj ends e f ∧ ∀ g, oneAdj ends e g ↔ oneAdj ends f g := by
  constructor
  · simp [oneAdj, ← h, hc]
  · intro g
    simp only [oneAdj, h]

theorem parallel_closed_twins (ends : E → Finset V) (e f : E)
    (h : ends e = ends f) (hne : e ≠ f) (hc : (ends e).card = 2) :
    manyAdj ends e f ∧ ∀ g, closedAdj ends e g ↔ closedAdj ends f g := by
  classical
  have he : (ends e).Nonempty := Finset.card_pos.mp (by omega)
  have hadj : manyAdj ends e f := ⟨hne, by simpa [← h] using he⟩
  refine ⟨hadj, ?_⟩
  intro g
  by_cases hge : g = e
  · subst g
    have hfe : manyAdj ends f e := ⟨hne.symm, by simpa [← h] using he⟩
    simp [closedAdj, hfe]
  by_cases hgf : g = f
  · subst g
    simp [closedAdj, hadj]
  simp [closedAdj, manyAdj, Ne.symm hge, Ne.symm hgf, h]

#print axioms parallel_open_twins
#print axioms parallel_closed_twins
end LeanMathProofs.Range1601_1650.N1613
