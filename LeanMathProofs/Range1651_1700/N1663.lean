import Mathlib
namespace LeanMathProofs.Range1651_1700.N1663
/- Azisah et al., EJGTA 14(1) 2026 Proposition 2.1 and Theorem 2.1:
equivalent edges incident with a dominant vertex constrain a resolving
set. Distance properties explicitly assumed; no graph construction. -/
variable {V : Type*} [DecidableEq V]
def edgeDistance (d : V → V → ℕ) (u a x : V) : ℕ := min (d u x) (d a x)

theorem dominant_edges_equivalent (d : V → V → ℕ) (u a b : V)
    (hself : d u u = 0) (hdom : ∀ x, x ≠ u → d u x = 1)
    (hpos : ∀ x y, x ≠ y → 1 ≤ d x y) :
    ∀ x, x ≠ a → x ≠ b → edgeDistance d u a x = edgeDistance d u b x := by
  intro x hxa hxb
  by_cases hx : x = u
  · subst x
    simp [edgeDistance,hself]
  · unfold edgeDistance
    rw [hdom x hx]
    rw [min_eq_left (hpos a x hxa.symm), min_eq_left (hpos b x hxb.symm)]

theorem equivalent_edge_resolution (d : V → V → ℕ) (u a b : V)
    (W : Finset V)
    (heq : ∀ x, x ≠ a → x ≠ b → edgeDistance d u a x = edgeDistance d u b x)
    (hres : ∃ x ∈ W, edgeDistance d u a x ≠ edgeDistance d u b x) :
    a ∈ W ∨ b ∈ W := by
  obtain ⟨x,hx,hd⟩ := hres
  by_cases ha : x = a
  · exact Or.inl (ha ▸ hx)
  by_cases hb : x = b
  · exact Or.inr (hb ▸ hx)
  exact False.elim (hd (heq x ha hb))

#print axioms dominant_edges_equivalent
#print axioms equivalent_edge_resolution
end LeanMathProofs.Range1651_1700.N1663
