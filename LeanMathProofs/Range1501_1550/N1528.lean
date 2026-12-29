import Mathlib

namespace LeanMathProofs.Range1501_1550.N1528

open Finset

/-- Among the 20 terms with index 0..19, count integer-valued terms. -/
noncomputable def integerIndices (a d : ℝ) : Finset (Fin 20) := by
  classical
  exact Finset.univ.filter (fun i => ∃ z : ℤ, a + (i.val:ℝ)*d = z)

theorem adjacent_integer (a d : ℝ) (i : ℕ) (x y : ℤ)
    (hx : a + (i:ℝ)*d = x) (hy : a + ((i+1:ℕ):ℝ)*d = y) :
    ∀ k : ℕ, ∃ z : ℤ, a + (k:ℝ)*d = z := by
  intro k
  have hd : d = (y:ℝ) - x := by push_cast at hy; linarith
  refine ⟨x + ((k:ℤ)-(i:ℤ))*(y-x), ?_⟩
  push_cast
  rw [hd] at hx ⊢
  linarith

/-- If each disjoint pair of positions contains at most one integer term, there are at most ten. -/
theorem no_eleven (a d : ℝ) : (integerIndices a d).card ≠ 11 := by
  classical
  intro hcard
  let f : Fin 20 → Fin 10 := fun i => ⟨i.val / 2, by omega⟩
  have hn : ¬ Set.InjOn f (integerIndices a d : Set (Fin 20)) := by
    intro h
    have h' := Finset.card_image_of_injOn (s:=integerIndices a d) h
    have hb := Finset.card_le_univ (s:=(integerIndices a d).image f)
    rw [h',hcard] at hb
    norm_num at hb
  unfold Set.InjOn at hn
  push_neg at hn
  obtain ⟨i,hi,j,hj,he,hne⟩ := hn
  have hi' : ∃ z : ℤ, a + (i.val:ℝ)*d = z := by
    simpa [integerIndices] using hi
  have hj' : ∃ z : ℤ, a + (j.val:ℝ)*d = z := by
    simpa [integerIndices] using hj
  obtain ⟨x,hx⟩ := hi'
  obtain ⟨y,hy⟩ := hj'
  have hep : i.val / 2 = j.val / 2 := by exact congrArg Fin.val he
  have hne' : i.val ≠ j.val := by intro h; exact hne (Fin.ext h)
  have hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val := by omega
  have hall : ∀ k : ℕ, ∃ z : ℤ, a +(k:ℝ)*d=z := by
    rcases hadj with hh|hh
    · rw [← hh] at hy
      exact adjacent_integer a d i.val x y hx hy
    · rw [← hh] at hx
      exact adjacent_integer a d j.val y x hy hx
  have hu : integerIndices a d = Finset.univ := by
    ext k
    simp [integerIndices,hall]
  rw [hu] at hcard
  norm_num at hcard

#print axioms adjacent_integer
#print axioms no_eleven

end LeanMathProofs.Range1501_1550.N1528
