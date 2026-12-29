import Mathlib
namespace LeanMathProofs.Range1651_1700.N1681
/- Barghi and DeFord, EJGTA 14(1), Proposition 3.2(i):
n independent paired vertices, each either swapped or stays.
Exact finite permutation representation of local rearrangements. -/
theorem pair_rearrangements (n : ℕ) :
    Fintype.card (Fin n → Equiv.Perm (Fin 2)) = 2^n := by
  classical
  simp [Fintype.card_perm, Nat.factorial]

theorem all_pairs_swapped (n : ℕ) :
    ∃ f : Fin n → Equiv.Perm (Fin 2), ∀ i v, f i v ≠ v := by
  refine ⟨fun _ => Equiv.swap 0 1, ?_⟩
  intro i v
  change Equiv.swap (0:Fin 2) 1 v ≠ v
  fin_cases v <;> decide

#print axioms pair_rearrangements
#print axioms all_pairs_swapped
end LeanMathProofs.Range1651_1700.N1681
