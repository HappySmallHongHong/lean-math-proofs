import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-!
# Euclid 2018 Q6(b)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2018/2018EuclidContest.html
A and B are endpoints of a 297 m road. Karuna runs A→B→A at 6 m/s
(turn at 49.5 s); Jorge runs B→A at 5 m/s (turn at 59.4 s), then A→B at
7.5 m/s. Both finish at t=99. Position functions below are exact piecewise
linear distances from A, including turn times. Meeting means equality.
-/
namespace LeanMathProofs.Range0201_0250.N0241
noncomputable def karuna (t : ℝ) : ℝ := if t≤99/2 then 6*t else 594-6*t
noncomputable def jorge (t : ℝ) : ℝ := if t≤297/5 then 297-5*t else (15/2)*(t-297/5)
theorem meeting_times (t : ℝ) (_ht : 0≤t) (_ht' : t≤99) :
    karuna t=jorge t ↔ t=27 ∨ t=77 := by
  constructor
  · intro he
    by_cases hk : t≤99/2 <;> by_cases hj : t≤297/5
    · simp [karuna,jorge,hk,hj] at he
      left; linarith
    · linarith
    · simp [karuna,jorge,hk,hj] at he
      linarith
    · simp [karuna,jorge,hk,hj] at he
      right; linarith
  · rintro (rfl|rfl) <;> norm_num [karuna,jorge]
#print axioms meeting_times
end LeanMathProofs.Range0201_0250.N0241
