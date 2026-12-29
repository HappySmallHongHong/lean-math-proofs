import Mathlib
namespace LeanMathProofs.Range1551_1600.N1573
def holm {n : ℕ} (p crit : Fin n → ℝ) (i : Fin n) := ∀ j : Fin n, j ≤ i → p j ≤ crit j
def hochberg {n : ℕ} (p crit : Fin n → ℝ) (i : Fin n) := ∃ j, i≤j ∧ p j≤crit j
theorem inclusion {n : ℕ} (p crit : Fin n → ℝ) (i : Fin n) :
    holm p crit i → hochberg p crit i := by
  intro h; exact ⟨i, le_rfl, h i le_rfl⟩
theorem initialSegments {n : ℕ} (p crit : Fin n → ℝ) (i k : Fin n) (h : i≤k) :
    (holm p crit k → holm p crit i) ∧ (hochberg p crit k → hochberg p crit i) := by
  constructor
  · intro hk j hj; exact hk j (le_trans hj h)
  · rintro ⟨j,hj,hp⟩; exact ⟨j,le_trans h hj,hp⟩
theorem strictExample :
    hochberg (fun _ : Fin 2 => (4:ℝ)/100) (fun j => if j=0 then (5:ℝ)/200 else 5/100) 0 ∧
    ¬ holm (fun _ : Fin 2 => (4:ℝ)/100) (fun j => if j=0 then (5:ℝ)/200 else 5/100) 0 := by
  constructor
  · exact ⟨1, by decide, by norm_num⟩
  · intro h; have := h 0 le_rfl; norm_num at this
#print axioms inclusion
#print axioms initialSegments
#print axioms strictExample
end LeanMathProofs.Range1551_1600.N1573
