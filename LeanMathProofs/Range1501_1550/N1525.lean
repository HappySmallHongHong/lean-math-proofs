import Mathlib

namespace LeanMathProofs.Range1501_1550.N1525

/-- The first tank shuts off at minute 111, while the second cannot reach capacity until minute 195. -/
noncomputable def volumeA (t : ℝ) : ℝ :=
  if t ≤ 15 then 20 + 10*t else if t ≤ 111 then 170 + 5*(t-15)
  else 650 - 5*(t-111)

noncomputable def volumeB (t : ℝ) : ℝ :=
  if t ≤ 20 then 15*t else 300 + 2*(t-20)

theorem shutoff_times : 170 + 5*((111:ℝ)-15) = 650 ∧ 300+2*((195:ℝ)-20)=650 := by norm_num
theorem capacities (t : ℝ) (h0 : 0 ≤ t) (h180 : t ≤ 180) :
  0 ≤ volumeA t ∧ volumeA t ≤ 650 ∧ 0 ≤ volumeB t ∧ volumeB t < 650 := by
  unfold volumeA volumeB
  split_ifs <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem equal_volumes (t : ℝ) (h0 : 0 ≤ t) (h180 : t ≤ 180) :
    volumeA t = volumeB t ↔ t=4 ∨ t=55 ∨ t=135 := by
  unfold volumeA volumeB
  split_ifs <;> constructor
  all_goals intro h
  all_goals first | (rcases h with rfl|rfl|rfl <;> norm_num at *) | (first | left; linarith | right; left; linarith | right; right; linarith)
#print axioms shutoff_times
#print axioms capacities
#print axioms equal_volumes

end LeanMathProofs.Range1501_1550.N1525
