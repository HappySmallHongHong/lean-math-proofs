import Mathlib.Tactic

namespace LeanMathProofs.Range1301_1350.N1333
/-! UKMT Maclaurin2023 question 5. 4×4 array; every adjacent 2×2 block has one of each of four colours. Use indicator-count formulation exactly equivalent to condition.
Primary source: https://ukmt.org.uk/wp-content/uploads/2023/08/Maclaurin_2023_Paper-3.pdf#page=3 -/
def indicator (f : ℕ → ℕ → Fin 4) (c : Fin 4) (i j : ℕ) : ℕ := if f i j=c then 1 else 0
def block (f : ℕ → ℕ → Fin 4) (c : Fin 4) (i j : ℕ) : ℕ :=
    indicator f c i j + indicator f c (i+1) j + indicator f c i (j+1) + indicator f c (i+1) (j+1)
theorem corner_count (f : ℕ → ℕ → Fin 4)
    (h : ∀ c i j, i<3 → j<3 → block f c i j=1) (c : Fin 4) :
    indicator f c 0 0 + indicator f c 0 3 + indicator f c 3 0 + indicator f c 3 3=1 := by
  have h00 := h c 0 0 (by decide) (by decide)
  have h01 := h c 0 1 (by decide) (by decide)
  have h02 := h c 0 2 (by decide) (by decide)
  have h10 := h c 1 0 (by decide) (by decide)
  have h11 := h c 1 1 (by decide) (by decide)
  have h12 := h c 1 2 (by decide) (by decide)
  have h20 := h c 2 0 (by decide) (by decide)
  have h21 := h c 2 1 (by decide) (by decide)
  have h22 := h c 2 2 (by decide) (by decide)
  norm_num [block] at *
  omega
theorem corners_distinct (f : ℕ → ℕ → Fin 4)
    (h : ∀ c i j, i<3 → j<3 → block f c i j=1) :
    f 0 0≠f 0 3 ∧ f 0 0≠f 3 0 ∧ f 0 0≠f 3 3 ∧
      f 0 3≠f 3 0 ∧ f 0 3≠f 3 3 ∧ f 3 0≠f 3 3 := by
  have h0 := corner_count f h (f 0 0)
  have h1 := corner_count f h (f 0 3)
  have h2 := corner_count f h (f 3 0)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals intro he
  all_goals simp [indicator,he] at h0 h1 h2
  all_goals omega
#print axioms corner_count
#print axioms corners_distinct
end LeanMathProofs.Range1301_1350.N1333
