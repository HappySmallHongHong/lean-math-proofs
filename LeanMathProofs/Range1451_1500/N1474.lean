import Mathlib

namespace LeanMathProofs.Range1451_1500.N1474

theorem additive_grid (r c : Fin 5 → ℤ) (x y : ℤ)
    (h : ∀ i j, r i+c j =
      (![![3,0,5,6,-2],![-2,-5,0,1,y],![5,2,x,8,0],
          ![0,-3,2,3,-5],![-4,-7,-2,-1,-9]] : Fin 5 → Fin 5 → ℤ) i j) :
    x=7 ∧ y= -7 := by
  have h00 := h 0 0
  have h02 := h 0 2
  have h20 := h 2 0
  have h22 := h 2 2
  have h04 := h 0 4
  have h10 := h 1 0
  have h14 := h 1 4
  simp at h00 h02 h20 h22 h04 h10 h14
  exact ⟨by omega,by omega⟩
theorem grid_witness : ∃ r c : Fin 5 → ℤ, ∀ i j, r i+c j =
      (![![3,0,5,6,-2],![-2,-5,0,1,-7],![5,2,7,8,0],
          ![0,-3,2,3,-5],![-4,-7,-2,-1,-9]] : Fin 5 → Fin 5 → ℤ) i j := by
  refine ⟨![3,-2,5,0,-4],![0,-3,2,3,-5],?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num

#print axioms additive_grid
#print axioms grid_witness

end LeanMathProofs.Range1451_1500.N1474
