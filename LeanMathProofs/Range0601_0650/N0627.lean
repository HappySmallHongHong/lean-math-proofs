import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic
namespace LeanMathProofs.Range0601_0650.N0627
open scoped BigOperators
lemma floor_term (k : ℕ) (hk : k<100) :
  ⌊Real.pi+(k:ℝ)/100⌋ = if k<86 then 3 else 4 := by
  have lo := Real.pi_gt_d2
  have hi := Real.pi_lt_d2
  split
  next h =>
    have h' : (k:ℝ)≤85 := by exact_mod_cast (show k≤85 by omega)
    have hk0 : 0≤(k:ℝ) := by positivity
    apply Int.floor_eq_iff.mpr
    constructor <;> norm_num <;> linarith
  next h =>
    have h' : 86≤(k:ℝ) := by exact_mod_cast (show 86≤k by omega)
    have hk' : (k:ℝ)≤99 := by exact_mod_cast (show k≤99 by omega)
    apply Int.floor_eq_iff.mpr
    constructor <;> norm_num <;> linarith
theorem solution : (∑ k ∈ Finset.range 100, ⌊Real.pi+(k:ℝ)/100⌋)=314 := by
  have h : ∑ k ∈ Finset.range 100, ⌊Real.pi+(k:ℝ)/100⌋ =
     ∑ k ∈ Finset.range 100, (if k<86 then 3 else 4 : ℤ) := by
    apply Finset.sum_congr rfl
    intro k hk
    exact floor_term k (Finset.mem_range.mp hk)
  rw [h]
  norm_num [Finset.sum_range_succ]
#print axioms solution
end LeanMathProofs.Range0601_0650.N0627
