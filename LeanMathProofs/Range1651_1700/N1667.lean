import Mathlib
namespace LeanMathProofs.Range1651_1700.N1667
/- Katanaga and Shiratama, EJGTA 14(1) 2026 Theorem 2.2 and
Corollary 2.3: permutation grid coordinates (σ(i)−1,n−i);
ascending segment iff inversion, hence exact finite count equality. -/
noncomputable def slope (i j a b : ℝ) : ℝ := (i-j)/(b-a)

theorem slope_inversion (i j a b : ℝ) (hij : i<j) :
    0 < slope i j a b ↔ b<a := by
  unfold slope
  constructor
  · intro h
    rcases div_pos_iff.mp h with h|h
    · linarith [h.1]
    · linarith [h.2]
  · intro h
    exact div_pos_of_neg_of_neg (by linarith) (by linarith)

theorem inversion_count {V : Type*} [DecidableEq V] (pairs : Finset (V×V))
    (idx val : V → ℝ) (h : ∀ p ∈ pairs, idx p.1 < idx p.2) :
    (pairs.filter (fun p => val p.2 < val p.1)).card =
      (pairs.filter (fun p => 0 < slope (idx p.1) (idx p.2) (val p.1) (val p.2))).card := by
  congr 1
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hp,hi⟩
    exact ⟨hp,(slope_inversion _ _ _ _ (h p hp)).mpr hi⟩
  · rintro ⟨hp,hi⟩
    exact ⟨hp,(slope_inversion _ _ _ _ (h p hp)).mp hi⟩

#print axioms slope_inversion
#print axioms inversion_count
end LeanMathProofs.Range1651_1700.N1667
