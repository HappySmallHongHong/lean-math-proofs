import Mathlib

namespace LeanMathProofs.Range1601_1650.N1604

/- Pervaiz et al., EJGTA14(2) (2026), Lemma 2.1: in the corona construction,
each selected attached vertex contributes a distance shifted by one from its
base vertex, with the same positive number c of selected vertices per copy.
The explicit finite product encodes that distance relation. -/

variable {V : Type*} [Fintype V]

abbrev shell (d : V → V → ℕ) (u : V) (t : ℕ) := {v : V // d u v = t}

abbrev shiftedShell (d : V → V → ℕ) (c : ℕ) (u : V) (t : ℕ) :=
  {p : V × Fin c // d u p.1 + 1 = t + 1}

private def shellEquiv (d : V → V → ℕ) (c : ℕ) (u : V) (t : ℕ) :
    shiftedShell d c u t ≃ (shell d u t × Fin c) where
  toFun x := (⟨x.val.1, Nat.add_right_cancel x.property⟩, x.val.2)
  invFun x := ⟨(x.1.val, x.2), congrArg (fun n => n + 1) x.1.property⟩
  left_inv x := by cases x; rfl
  right_inv x := by rcases x with ⟨⟨v,hv⟩, j⟩; rfl

noncomputable def shellCount (d : V → V → ℕ) (u : V) (t : ℕ) : ℕ :=
  Fintype.card (shell d u t)

noncomputable def shiftedCount (d : V → V → ℕ) (c : ℕ) (u : V) (t : ℕ) : ℕ :=
  Fintype.card (shiftedShell d c u t)

theorem shift_multiplicity (d : V → V → ℕ) (c : ℕ) (u : V) (t : ℕ) :
    shiftedCount d c u t = shellCount d u t * c := by
  unfold shiftedCount shellCount
  rw [Fintype.card_congr (shellEquiv d c u t), Fintype.card_prod, Fintype.card_fin]

theorem distinct_histograms (d : V → V → ℕ) {c : ℕ} (hc : 0 < c)
    (u v : V) (h : ∃ t, shellCount d u t ≠ shellCount d v t) :
    ∃ t, shiftedCount d c u t ≠ shiftedCount d c v t := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_⟩
  rw [shift_multiplicity, shift_multiplicity]
  intro hEq
  exact ht (Nat.eq_of_mul_eq_mul_right hc hEq)

#print axioms shift_multiplicity
#print axioms distinct_histograms
end LeanMathProofs.Range1601_1650.N1604
