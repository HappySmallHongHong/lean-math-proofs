import Mathlib
/-! INTEGERS 26A A21 Theorem1 proof pp4–5. Exceptional index inclusion for transformed sequences and finite cardinality bound, with explicit Padovan linear transform model and exact local formula witness. No limit theorem asserted. -/
namespace LeanMathProofs.Range1851_1900.N1852
noncomputable def bad (N : ℕ) (x : ℕ → ℝ) (L ε : ℝ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun k => ε ≤ |x k-L|)
noncomputable def exceptional (N : ℕ) (x y : ℕ → ℝ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun k => x k≠y k)
noncomputable section
open Classical
theorem inclusion (N : ℕ) (x y : ℕ → ℝ) (L ε : ℝ) :
    bad N x L ε ⊆ exceptional N x y ∪ bad N y L ε := by
  intro k hk
  simp only [bad,exceptional,Finset.mem_filter,Finset.mem_union] at *
  by_cases h:x k=y k
  · exact Or.inr ⟨hk.1,by simpa [h] using hk.2⟩
  · exact Or.inl ⟨hk.1,h⟩
theorem count_bound (N : ℕ) (x y : ℕ → ℝ) (L ε : ℝ) :
    (bad N x L ε).card ≤ (exceptional N x y).card + (bad N y L ε).card :=
  (Finset.card_le_card (inclusion N x y L ε)).trans (Finset.card_union_le _ _)
theorem density_bound (N : ℕ) (hN : 0<N) (x y : ℕ → ℝ) (L ε : ℝ) :
    ((bad N x L ε).card : ℝ)/N ≤ ((exceptional N x y).card : ℝ)/N + ((bad N y L ε).card : ℝ)/N := by
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast count_bound N x y L ε
def padovan : ℕ → ℕ
 | 0 => 1 | 1 => 1 | 2 => 1 | n+3 => padovan n+padovan (n+1)
noncomputable def transform (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (padovan (n+3) : ℝ)/padovan n*x (n-1)-(padovan (n+1) : ℝ)/padovan n*x n
theorem transform_witness : transform (fun n => n) 2 = -1 := by norm_num [transform,padovan]
open Filter Topology
theorem statistical_transfer (x y : ℕ → ℝ) (L ε : ℝ)
    (hy : Tendsto (fun N : ℕ => ((bad N (transform y) L ε).card : ℝ)/N) atTop (𝓝 0))
    (he : Tendsto (fun N : ℕ => ((exceptional N (transform x) (transform y)).card : ℝ)/N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ((bad N (transform x) L ε).card : ℝ)/N) atTop (𝓝 0) := by
  apply squeeze_zero (fun N => by positivity) (fun N => ?_) (by simpa using he.add hy)
  by_cases hN : N=0
  · simp [hN]
  · exact density_bound N (Nat.pos_of_ne_zero hN) (transform x) (transform y) L ε
end
#print axioms LeanMathProofs.Range1851_1900.N1852.inclusion
#print axioms LeanMathProofs.Range1851_1900.N1852.count_bound
#print axioms LeanMathProofs.Range1851_1900.N1852.density_bound
#print axioms LeanMathProofs.Range1851_1900.N1852.transform_witness
#print axioms LeanMathProofs.Range1851_1900.N1852.statistical_transfer
end LeanMathProofs.Range1851_1900.N1852
