import Mathlib
namespace LeanMathProofs.Range1651_1700.N1682
/- Boncompagni, JIS 29 (2026) Article 26.6.7, Proposition 17.
Comb lattice points: nondecreasing x coordinates, independent y_i≤x_i;
their finite count equals the weighted complete homogeneous sum.
The integer-lattice model is explicit. -/
def MonoX (n k : ℕ) := {x : Fin n → Fin (k+1) // Monotone x}

noncomputable instance (n k : ℕ) : Fintype (MonoX n k) := by
  classical
  unfold MonoX
  infer_instance

def CombLattice (n k : ℕ) :=
  Σ x : MonoX n k, ∀ i : Fin n, Fin ((x.val i).val+1)

noncomputable instance (n k : ℕ) : Fintype (CombLattice n k) := by
  classical
  unfold CombLattice
  infer_instance

theorem comb_lattice_count (n k : ℕ) :
    Fintype.card (CombLattice n k) =
      ∑ x : MonoX n k, ∏ i : Fin n, ((x.val i).val+1) := by
  classical
  rw [show Fintype.card (CombLattice n k) = Fintype.card (Σ x : MonoX n k, ∀ i : Fin n, Fin ((x.val i).val+1)) by
    exact Fintype.card_congr (Equiv.refl _)]
  rw [Fintype.card_sigma]
  simp

#print axioms comb_lattice_count
end LeanMathProofs.Range1651_1700.N1682
