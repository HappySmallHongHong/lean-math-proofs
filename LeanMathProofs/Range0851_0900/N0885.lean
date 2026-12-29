import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
namespace LeanMathProofs.Range0851_0900.N0885
/-- Independent rolls, the game stops on either face 2 or 5. -/
def wins : Fin 6 → Bool := fun f => f.val+1 == 2 || f.val+1 == 5
theorem winning_faces : (Finset.univ.filter fun f : Fin 6 => wins f).card=2 := by decide +kernel

noncomputable def firstWin (n : ℕ) : ℝ := ((2:ℝ)/3)^(2*n)/3
noncomputable def secondWin (n : ℕ) : ℝ := ((2:ℝ)/3)^(2*n+1)/3

/-- Probability mass for first player winning on round n (zero-indexed). -/
theorem first_probability : HasSum firstWin (3/5) := by
  have hn : ‖(4/9:ℝ)‖ < 1 := by norm_num
  have h : HasSum (fun n : ℕ => ((4/9:ℝ)^n)) (1/(1-4/9)) := by
    simpa [one_div] using hasSum_geometric_of_norm_lt_one hn
  have h' := h.mul_left (1/3:ℝ)
  norm_num at h'
  convert h' using 1
  funext n
  unfold firstWin
  rw [pow_mul]
  norm_num
  ring

theorem second_probability : HasSum secondWin (2/5) := by
  have h' := first_probability.mul_left (2/3:ℝ)
  norm_num at h'
  convert h' using 1
  funext n
  unfold firstWin secondWin
  rw [pow_succ]
  ring

theorem eventual_end : HasSum (fun n => firstWin n+secondWin n) 1 := by
  convert first_probability.add second_probability using 1; norm_num
#print axioms winning_faces
#print axioms first_probability
#print axioms second_probability
#print axioms eventual_end
end LeanMathProofs.Range0851_0900.N0885
