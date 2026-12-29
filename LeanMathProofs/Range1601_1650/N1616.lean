import Mathlib
namespace LeanMathProofs.Range1601_1650.N1616
/- Atangana et al., EJGTA 2026, Corollary 1.2: for a signed digon
rotate one endpoint to zero. Positive and negative edge constraints
compare the other endpoint to zero and the antipode r/2. -/
def circleDist (r x y : ℝ) : ℝ := min |x-y| (r-|x-y|)
def digonFeasible (r : ℝ) : Prop :=
  ∃ y : ℝ, 0 ≤ y ∧ y < r ∧
    1 ≤ circleDist r 0 y ∧ 1 ≤ circleDist r (r/2) y

theorem digon_circular_bound (r : ℝ) : digonFeasible r ↔ 4 ≤ r := by
  constructor
  · rintro ⟨y,hy,hy',hp,hn⟩
    have hp' : 1 ≤ y ∧ 1 ≤ r-y := by
      simpa [circleDist, abs_of_nonneg hy, abs_sub_comm] using hp
    have hn' : 1 ≤ |r/2-y| := le_trans hn (min_le_left _ _)
    rcases le_total (r/2) y with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hn'
      linarith [hp'.2]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hn'
      linarith [hp'.1]
  · intro hr
    refine ⟨1, by norm_num, by linarith, ?_, ?_⟩
    · simp [circleDist, le_min_iff]
      linarith
    · have hh : 0 ≤ r/2-1 := by linarith
      simp [circleDist, abs_of_nonneg hh, le_min_iff]
      constructor <;> linarith

theorem digon_four_color_witness : digonFeasible 4 :=
  (digon_circular_bound 4).mpr (by norm_num)

#print axioms digon_circular_bound
#print axioms digon_four_color_witness
end LeanMathProofs.Range1601_1650.N1616
