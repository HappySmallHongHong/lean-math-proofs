import Mathlib
namespace LeanMathProofs.Range1651_1700.N1692
noncomputable section
open scoped BigOperators
def part (k : ℝ) (r : ℕ) := 1/(k+r)
def score {ι : Type*} (s : Finset ι) (k : ℝ) (r : ι → ℕ) := ∑ j ∈ s,part k (r j)
theorem adjacent_gain (k : ℝ) (r : ℕ) (hk : 0<k) :
    part k r-part k (r+1) = 1/((k+r)*(k+r+1)) := by
  unfold part
  push_cast
  have h1 : k+(r:ℝ)≠0 := ne_of_gt (by positivity)
  have h2 : k+(r:ℝ)+1≠0 := ne_of_gt (by positivity)
  rw [←add_assoc k]
  field_simp [h1,h2]
theorem monotone_rank (k : ℝ) (r t : ℕ) (hk : 0<k) (h : r≤t) : part k t ≤ part k r := by
  unfold part
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast add_le_add_left (show (r:ℝ)≤t by exact_mod_cast h) k)
theorem dominance {ι : Type*} (s : Finset ι) (k : ℝ) (r t : ι → ℕ) (hk : 0<k)
    (h : ∀ j ∈ s,r j≤t j) : score s k t ≤ score s k r := by
  unfold score
  apply Finset.sum_le_sum
  intro j hj
  exact monotone_rank k _ _ hk (h j hj)
theorem witness : score ({0,1}:Finset ℕ) 60 (fun _ => 1) = 2/61 := by norm_num [score,part]
#print axioms adjacent_gain
#print axioms monotone_rank
#print axioms dominance
#print axioms witness
end
end LeanMathProofs.Range1651_1700.N1692
