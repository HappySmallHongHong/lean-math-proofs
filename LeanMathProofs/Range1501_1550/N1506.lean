import Mathlib
namespace LeanMathProofs.Range1501_1550.N1506
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def dominates (D : Finset V) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

def outsideNeighbors (D : Finset V) (v : V) : Finset V :=
  Finset.univ.filter fun w => w ∉ D ∧ G.Adj v w

def certified (D : Finset V) : Prop :=
  dominates G D ∧ ∀ v ∈ D,
    (outsideNeighbors G D v).card = 0 ∨ 2 ≤ (outsideNeighbors G D v).card

def minimalD (D : Finset V) : Prop :=
  dominates G D ∧ ∀ E, dominates G E → D.card ≤ E.card

-- Miotk, Thm 2.1, equality of minimum cardinalities expressed by existence
-- of a certified minimum dominating set; finite universe itself certified.
theorem no_shadowed (hno : ∀ v, ∃ u, G.Adj v u)
    (D : Finset V) (hD : minimalD G D) (v : V) (hv : v ∈ D) :
    (outsideNeighbors G D v).card ≠ 0 := by
  intro hz
  have he : outsideNeighbors G D v = ∅ := Finset.card_eq_zero.mp hz
  have hd : dominates G (D.erase v) := by
    intro u
    by_cases hu : u = v
    · subst u
      obtain ⟨w, hw⟩ := hno v
      have hwd : w ∈ D := by
        by_contra h
        have : w ∈ outsideNeighbors G D v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hw⟩
        rw [he] at this
        simp at this
      exact Or.inr ⟨w, Finset.mem_erase.mpr ⟨fun h => G.loopless v (h ▸ hw), hwd⟩, hw⟩
    · rcases hD.1 u with h | ⟨w, hw, huw⟩
      · exact Or.inl (Finset.mem_erase.mpr ⟨hu,h⟩)
      · by_cases hwv : w = v
        · subst w
          by_cases hud : u ∈ D
          · exact Or.inl (Finset.mem_erase.mpr ⟨hu,hud⟩)
          · have : u ∈ outsideNeighbors G D v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hud,G.symm huw⟩
            rw [he] at this
            simp at this
        · exact Or.inr ⟨w,Finset.mem_erase.mpr ⟨hwv,hw⟩,huw⟩
  have hcard := hD.2 _ hd
  have hpos : 0 < D.card := Finset.card_pos.mpr ⟨v,hv⟩
  rw [Finset.card_erase_of_mem hv] at hcard
  omega

theorem equal_minimum_iff_two_domination
    (hno : ∀ v, ∃ u, G.Adj v u) :
    (∃ D, minimalD G D ∧ certified G D) ↔
      ∃ D, minimalD G D ∧ ∀ v ∈ D, 2 ≤ (outsideNeighbors G D v).card := by
  constructor
  · rintro ⟨D, hm, hc⟩
    refine ⟨D,hm,?_⟩
    intro v hv
    exact (hc.2 v hv).resolve_left (no_shadowed G hno D hm v hv)
  · rintro ⟨D,hm,h⟩
    exact ⟨D,hm,hm.1,fun v hv => Or.inr (h v hv)⟩
#print axioms no_shadowed
#print axioms equal_minimum_iff_two_domination
end LeanMathProofs.Range1501_1550.N1506
