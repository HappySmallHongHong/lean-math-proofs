import Mathlib

namespace LeanMathProofs.Range1451_1500.N1485

-- A four-flip outcome is represented by the subset of positions showing heads.
-- From bottom-right to top-left two up steps and two left steps are necessary,
-- and every ordering of those moves stays on the grid by monotonicity.
def successful : Finset (Finset (Fin 4)) := Finset.univ.powersetCard 2

theorem success_characterization (s : Finset (Fin 4)) :
    s ∈ successful ↔ s.card=2 := by simp [successful]

theorem success_count : successful.card=6 := by
  norm_num [successful, Finset.card_powersetCard, Nat.choose]

theorem outcome_count : ((Finset.univ : Finset (Fin 4)).powerset).card=16 := by
  simp [Finset.card_powerset]

theorem probability :
    (successful.card : ℚ) / (((Finset.univ : Finset (Fin 4)).powerset).card : ℚ)=3/8 := by
  rw [success_count,outcome_count]
  norm_num

-- Prefix counts are bounded by their total counts, so an outcome with two
-- heads and two tails never moves off-grid before the fourth flip.
theorem stays_on_grid (s : Finset (Fin 4)) (hs : s ∈ successful) (k : ℕ) :
    (s.filter (fun i => i.val < k)).card ≤ 2 ∧
    ((sᶜ).filter (fun i => i.val < k)).card ≤ 2 := by
  have hc := (success_characterization s).mp hs
  have hd : (sᶜ).card = 2 := by
    rw [Finset.card_compl, Fintype.card_fin, hc]
  constructor
  · rw [← hc]
    exact Finset.card_filter_le _ _
  · rw [← hd]
    exact Finset.card_filter_le _ _

theorem endpoint_timing (heads tails flips : ℕ) (h : heads+tails=flips)
    (he : heads=2 ∧ tails=2) : flips=4 := by omega

#print axioms stays_on_grid
#print axioms endpoint_timing
#print axioms success_characterization
#print axioms success_count
#print axioms outcome_count
#print axioms probability

end LeanMathProofs.Range1451_1500.N1485
