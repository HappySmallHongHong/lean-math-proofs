import Mathlib
namespace LeanMathProofs.Range1651_1700.N1689
noncomputable section
open scoped BigOperators
def sourceScore {ι : Type*} (s : Finset ι) (b c : ι → ℝ) (m : ℝ) (i : ι) :=
  b i + (m * ∑ j ∈ s,c j)/(c i * ∑ j ∈ s,m/c j)
def score {ι : Type*} (s : Finset ι) (b c : ι → ℝ) (i : ι) :=
  b i + (∑ j ∈ s,c j)/(c i * ∑ j ∈ s,1/c j)
theorem source_simplification {ι : Type*} (s : Finset ι) (b c : ι → ℝ) (m : ℝ) (i : ι)
    (hm : 0 < m) (hi : i ∈ s) (hc : ∀ j ∈ s, 0 < c j) :
    sourceScore s b c m i = score s b c i := by
  have hs : 0 < ∑ j ∈ s,1/c j := Finset.sum_pos (fun j hj => one_div_pos.mpr (hc j hj)) ⟨i,hi⟩
  have hsum : (∑ j ∈ s,m/c j)=m*(∑ j ∈ s,1/c j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  unfold sourceScore score
  rw [hsum]
  congr 1
  field_simp [ne_of_gt hm,ne_of_gt (hc i hi),ne_of_gt hs]
  ring
theorem budget_conservation {ι : Type*} (s : Finset ι) (b c : ι → ℝ)
    (hne : s.Nonempty) (hc : ∀ j ∈ s,0 < c j) :
    ∑ i ∈ s,score s b c i = (∑ j ∈ s,b j)+(∑ j ∈ s,c j) := by
  have hs : 0 < ∑ j ∈ s,1/c j := Finset.sum_pos (fun j hj => one_div_pos.mpr (hc j hj)) hne
  unfold score
  rw [Finset.sum_add_distrib]
  congr 1
  calc
    (∑ i ∈ s, (∑ j ∈ s,c j)/(c i * ∑ j ∈ s,1/c j)) =
      (∑ j ∈ s,c j)/(∑ j ∈ s,1/c j)*(∑ i ∈ s,1/c i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
    _ = ∑ j ∈ s,c j := div_mul_cancel₀ _ (ne_of_gt hs)
theorem witness : score ({0}:Finset ℕ) (fun _ => 2) (fun _ => 3) 0 = 5 := by norm_num [score]
#print axioms source_simplification
#print axioms budget_conservation
#print axioms witness
end
end LeanMathProofs.Range1651_1700.N1689
