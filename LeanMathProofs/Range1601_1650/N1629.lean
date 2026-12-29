import Mathlib
noncomputable section
namespace LeanMathProofs.Range1601_1650.N1629

-- m = number of unordered pairs; r,c = positive same-cluster pair totals;
-- z = same-cluster in both. Nondegenerate positive adjustment denominator.
def adjustedRand (m r c z : ℝ) := (z-r*c/m)/((r+c)/2-r*c/m)
theorem upper_and_perfect (m r c z : ℝ) (hzr : z ≤ r) (hzc : z ≤ c)
    (hd : 0 < (r+c)/2-r*c/m) :
    adjustedRand m r c z ≤ 1 ∧ (adjustedRand m r c z = 1 ↔ z=r ∧ z=c) := by
  unfold adjustedRand
  constructor
  · apply (div_le_iff₀ hd).2; linarith
  · rw [div_eq_iff (ne_of_gt hd)]
    constructor
    · intro h; constructor <;> linarith
    · rintro ⟨h1,h2⟩; linarith
theorem swap_partitions (m r c z : ℝ) :
    adjustedRand m r c z = adjustedRand m c r z := by
  unfold adjustedRand
  rw [mul_comm c r, add_comm c r]
theorem pair_count_source_bridge (a b c d : ℝ)
    (hm : a+b+c+d ≠ 0) :
    adjustedRand (a+b+c+d) (a+b) (a+c) a =
    ((a+b+c+d)*(a+d)-((a+b)*(a+c)+(c+d)*(b+d))) /
    ((a+b+c+d)^2-((a+b)*(a+c)+(c+d)*(b+d))) := by
  have hN : (a+b+c+d)*(a+d)-((a+b)*(a+c)+(c+d)*(b+d)) =
      2*(a+b+c+d)*(a-(a+b)*(a+c)/(a+b+c+d)) := by
    field_simp [hm]
    ring
  have hD : (a+b+c+d)^2-((a+b)*(a+c)+(c+d)*(b+d)) =
      2*(a+b+c+d)*((a+b+(a+c))/2-(a+b)*(a+c)/(a+b+c+d)) := by
    field_simp [hm]
    ring
  unfold adjustedRand
  rw [hN,hD]
  field_simp [hm]
  ring
#print axioms pair_count_source_bridge
#print axioms upper_and_perfect
#print axioms swap_partitions
end LeanMathProofs.Range1601_1650.N1629
