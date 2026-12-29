import Mathlib
namespace LeanMathProofs.Range1651_1700.N1688
noncomputable section
open scoped BigOperators
def score {ι : Type*} (s : Finset ι) (v g : ι → ℝ) := ∑ j ∈ s, (v j-g j)
theorem border_independent_difference {ι : Type*} (s : Finset ι) (v w g : ι → ℝ) :
    score s v g - score s w g = ∑ j ∈ s,(v j-w j) := by
  unfold score
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring
theorem same_order_every_border {ι : Type*} (s : Finset ι) (v w g h : ι → ℝ) :
    score s v g < score s w g ↔ score s v h < score s w h := by
  have h1 := border_independent_difference s v w g
  have h2 := border_independent_difference s v w h
  constructor <;> intro h3 <;> linarith
theorem dominance_strict {ι : Type*} (s : Finset ι) (v w g : ι → ℝ)
    (h : ∀ j ∈ s, v j ≤ w j) (hstrict : ∃ j ∈ s, v j < w j) :
    score s v g < score s w g := by
  obtain ⟨i,hi,hl⟩ := hstrict
  unfold score
  exact Finset.sum_lt_sum (fun j hj => sub_le_sub_right (h j hj) _) ⟨i,hi,sub_lt_sub_right hl _⟩
theorem witness : score ({0,1}:Finset ℕ) (fun _ => 3) (fun _ => 1) = 4 := by norm_num [score]
#print axioms border_independent_difference
#print axioms same_order_every_border
#print axioms dominance_strict
#print axioms witness
end
end LeanMathProofs.Range1651_1700.N1688
