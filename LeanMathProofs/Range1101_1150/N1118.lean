import Mathlib.Tactic
import Mathlib.Data.Finset.Card
/- Degree equitable domination in graphs, https://imi.pmf.kg.ac.rs/kjm/pub/13087064440837_kjom35__1__-17.pdf .
Finite simple graph variant using neighbor counts.
-/
namespace LeanMathProofs.Range1101_1150.N1118
variable {V : Type*} [Fintype V] [DecidableEq V]
structure Graph (V : Type*) where
  Adj : V → V → Prop
  symm : ∀ {a b}, Adj a b → Adj b a
  loopless : ∀ a, ¬ Adj a a
variable (G : Graph V) [DecidableRel G.Adj]
def degree (v : V) : ℕ := (Finset.univ.filter (G.Adj v)).card
def Equitable (D : Finset V) : Prop := ∀ v, v∉D → ∃ u∈D,
    G.Adj v u ∧ degree G v ≤ degree G u+1 ∧ degree G u ≤ degree G v+1
def Ordinary (D : Finset V) : Prop := ∀ v, v∉D → ∃ u∈D, G.Adj v u
omit [DecidableEq V] in theorem ordinary {D : Finset V} (h : Equitable G D) : Ordinary G D := by
  intro v hv
  obtain ⟨u,hu,hadj,_,_⟩ := h v hv
  exact ⟨u,hu,hadj⟩
omit [DecidableEq V] in theorem regular_equivalence (D : Finset V) (h : ∀ u v, degree G u=degree G v) :
    Equitable G D ↔ Ordinary G D := by
  refine ⟨ordinary G,?_⟩
  intro ho v hv
  obtain ⟨u,hu,ha⟩ := ho v hv
  exact ⟨u,hu,ha,by rw [h v u]; omega,by rw [h u v]; omega⟩
omit [DecidableEq V] in theorem forced_vertex {D : Finset V} (h : Equitable G D) (v : V)
    (hd : ∀ u, G.Adj v u → degree G v > degree G u+1 ∨ degree G u > degree G v+1) :
    v∈D := by
  by_contra hv
  obtain ⟨u,_,ha,h1,h2⟩ := h v hv
  rcases hd u ha with h'|h' <;> omega
def star : Graph (Fin 4) where
  Adj a b := (a=0 ∧ b≠0) ∨ (b=0 ∧ a≠0)
  symm := by intro a b; tauto
  loopless := by intro a; simp
instance : DecidableRel star.Adj := fun a b => inferInstanceAs (Decidable ((a=0 ∧ b≠0) ∨ (b=0 ∧ a≠0)))
theorem star_model : Ordinary star {0} ∧ ¬Equitable star {0} := by unfold Ordinary Equitable degree; decide
#print axioms ordinary
#print axioms regular_equivalence
#print axioms forced_vertex
#print axioms star_model
end LeanMathProofs.Range1101_1150.N1118
