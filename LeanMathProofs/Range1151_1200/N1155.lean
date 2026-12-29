import Mathlib.Tactic
import Mathlib.Data.Finset.Card
/- Restrained domination in graphs, Discrete Mathematics,
DOI 10.1016/S0012-365X(99)00016-3.
-/
namespace LeanMathProofs.Range1151_1200.N1155
variable {V : Type*} [Fintype V] [DecidableEq V]
structure Graph (V : Type*) where
  Adj : V → V → Prop
  symm : ∀ {a b}, Adj a b → Adj b a
  loopless : ∀ a, ¬ Adj a a
variable (G : Graph V) [DecidableRel G.Adj]
def Restrained (D : Finset V) : Prop := ∀ v, v∉D →
    (∃ u∈D, G.Adj v u) ∧ (∃ w∉D, G.Adj v w)
def degree (v : V) : ℕ := (Finset.univ.filter (G.Adj v)).card
theorem outside_degree {D : Finset V} (h : Restrained G D) {v : V} (hv : v∉D) :
    2≤degree G v := by
  obtain ⟨⟨u,hu,huv⟩,⟨w,hw,hwv⟩⟩ := h v hv
  have hne : u≠w := fun e => hw (e ▸ hu)
  have hsub : ({u,w} : Finset V) ⊆ Finset.univ.filter (G.Adj v) := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl <;> simp [huv,hwv]
  have hc := Finset.card_le_card hsub
  simp [hne] at hc
  exact hc
theorem low_degree_forced {D : Finset V} (h : Restrained G D) {v : V}
    (hd : degree G v≤1) : v∈D := by
  by_contra hv
  have := outside_degree G h hv
  omega
def complete (n : ℕ) : Graph (Fin n) where
  Adj a b := a ≠ b
  symm := by intro a b h; exact Ne.symm h
  loopless := fun a => not_not_intro rfl
instance (n : ℕ) : DecidableRel (complete n).Adj := fun a b => inferInstanceAs (Decidable (a ≠ b))
theorem complete_triangle_model : Restrained (complete 3) {0} := by unfold Restrained; decide
theorem complete_edge_fails : ¬ Restrained (complete 2) {0} := by unfold Restrained; decide
#print axioms outside_degree
#print axioms low_degree_forced
#print axioms complete_triangle_model
#print axioms complete_edge_fails
end LeanMathProofs.Range1151_1200.N1155
