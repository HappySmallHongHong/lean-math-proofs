import Mathlib.Tactic
import Mathlib.Data.Finset.Powerset

namespace LeanMathProofs.Range1451_1500.N1460
/-! UKMT Junior Mathematical Olympiad 2026 Q4. A cube vertex is encoded by three binary coordinates; select three distinct vertices, not all on a common face. Since labels are bijective, count independent of chosen labeling.
Official problem: https://ukmt.org.uk/wp-content/uploads/2026/06/JMO_Paper_2026-2.pdf#page=2 -/
abbrev Vertex := Fin 3 → Fin 2
def admissible (s : Finset Vertex) : Prop :=
    ∀ i : Fin 3, ¬∃ c : Fin 2, ∀ v∈s, v i=c
instance (s : Finset Vertex) : Decidable (admissible s) := by unfold admissible; infer_instance
def triples : Finset (Finset Vertex) :=
    (Finset.univ.powersetCard 3).filter admissible
theorem membership (s : Finset Vertex) :
    s∈triples ↔ s.card=3 ∧ admissible s := by simp [triples,Finset.mem_powersetCard]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem count : triples.card=32 := by decide
theorem sanity :
    admissible ({![0,0,0],![1,1,0],![0,1,1]} : Finset Vertex) ∧
    ¬admissible ({![0,0,0],![1,0,0],![0,1,0]} : Finset Vertex) := by decide
#print axioms membership
#print axioms count
#print axioms sanity
end LeanMathProofs.Range1451_1500.N1460
