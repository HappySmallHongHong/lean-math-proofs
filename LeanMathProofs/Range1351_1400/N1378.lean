import Mathlib.Tactic
/-! Howell H(s,2n), Stinson et al. exact row/column Latin and unordered
pair non-repetition. Full case s=n; every cell contains a pair. -/
namespace LeanMathProofs.Range1351_1400.N1378
open Finset

def Howell {n : ℕ} (f : Fin n → Fin n → Finset (Fin (2*n))) : Prop :=
  (∀ i j, (f i j).card=2) ∧
  (∀ i x, ∃! j, x∈f i j) ∧
  (∀ j x, ∃! i, x∈f i j) ∧
  (∀ i j k l, f i j=f k l → i=k ∧ j=l)

def pair3 (i j : Fin 3) : Finset (Fin 6) :=
  {⟨(i+j).val,by have h := (i+j).isLt; omega⟩,
   ⟨3+(i+2*j).val,by have h := (i+2*j).isLt; omega⟩}

theorem three_model : Howell pair3 := by
  unfold Howell
  constructor
  · decide
  constructor
  · unfold ExistsUnique; decide
  constructor
  · unfold ExistsUnique; decide
  · decide

theorem two_obstruction (f : Fin 2 → Fin 2 → Finset (Fin 4)) : ¬ Howell f := by
  intro h
  obtain ⟨_,hrow,hcol,hinj⟩ := h
  have hR (x : Fin 4) : x∈f 0 0 ↔ x∉f 0 1 := by
    obtain ⟨j,hj,hu⟩ := hrow 0 x
    constructor
    · intro hx hy
      have h0 := hu 0 hx
      have h1 := hu 1 hy
      exact (by decide : (0:Fin 2)≠1) (h0.trans h1.symm)
    · intro hx
      fin_cases j
      · simpa using hj
      · exact False.elim (hx (by simpa using hj))
  have hC (x : Fin 4) : x∈f 1 1 ↔ x∉f 0 1 := by
    obtain ⟨i,hi,hu⟩ := hcol 1 x
    constructor
    · intro hx hy
      have h1 := hu 1 hx
      have h0 := hu 0 hy
      exact (by decide : (0:Fin 2)≠1) (h0.trans h1.symm)
    · intro hx
      fin_cases i
      · exact False.elim (hx (by simpa using hi))
      · simpa using hi
  have he : f 0 0=f 1 1 := by
    ext x
    exact (hR x).trans (hC x).symm
  exact (by decide : (0:Fin 2)≠1) (hinj 0 0 1 1 he).1
#print axioms three_model
#print axioms two_obstruction
end LeanMathProofs.Range1351_1400.N1378
