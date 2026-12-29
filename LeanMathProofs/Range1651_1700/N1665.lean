import Mathlib
namespace LeanMathProofs.Range1651_1700.N1665
/- Barghi and DeFord, EJGTA 14(1) 2026 Lemma 2.1.
Matched product: within-layer edges and inter-layer matching copies
are disjoint; exact finite type encoding, no graph realization. -/
variable {K E : Type*} [Fintype K] [Fintype E]

theorem matched_product_vertices (n : ℕ) :
    Fintype.card (K × Fin n) = Fintype.card K * n := by simp

theorem matched_product_edges (n : ℕ) (L : K → Type*) [∀ k, Fintype (L k)] :
    Fintype.card ((Σ k, L k) ⊕ (E × Fin n)) =
      (∑ k, Fintype.card (L k)) + Fintype.card E * n := by simp

theorem complete_matched_interlayer (k n : ℕ) :
    Fintype.card (Fin (Nat.choose k 2) × Fin n) = Nat.choose k 2 * n := by simp

#print axioms matched_product_vertices
#print axioms matched_product_edges
#print axioms complete_matched_interlayer
end LeanMathProofs.Range1651_1700.N1665
