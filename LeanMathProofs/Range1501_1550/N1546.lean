import Mathlib

open scoped BigOperators
namespace LeanMathProofs.Range1501_1550.N1546

-- Czap, DML 18 (2026), Theorem 1.4: bipartite degree-table obstruction.
theorem forcedSaturated (k : ℕ) (hk : 0<k)
    (a : Fin (3*k) → ℕ) (b : Fin (4*k) → ℕ)
    (ha : ∀ i, 0<a i ∧ Even (a i) ∧ a i≤4)
    (hb : ∀ i, 0<b i ∧ Even (b i) ∧ b i≤3)
    (hs : ∑ i,a i=∑ i,b i) :
    ∃ i, a i=4 := by
  by_contra! h
  have ha2 : ∀ i, a i=2 := by
    intro i
    obtain ⟨hp,⟨j,hj⟩,hl⟩ := ha i
    have := h i
    omega
  have hb2 : ∀ i, b i=2 := by
    intro i
    obtain ⟨hp,⟨j,hj⟩,hl⟩ := hb i
    omega
  simp [ha2,hb2] at hs
  omega

#print axioms forcedSaturated

end LeanMathProofs.Range1501_1550.N1546
