import Mathlib

namespace LeanMathProofs.Range1601_1650.N1603

/- Gautam et al., EJGTA 14(2) (2026), Theorem 3.1: binary integer constraints
characterize P3-convex domination. The common-neighbor condition uses distinct
endpoints; domination is existential. -/

open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

def incidence (D : Finset V) (v : V) : ℤ := if v ∈ D then 1 else 0

def dominates (R : V → V → Prop) (D : Finset V) : Prop :=
  ∀ v, v ∈ D ∨ ∃ u, R v u ∧ u ∈ D

def p3convex (R : V → V → Prop) (D : Finset V) : Prop :=
  ∀ u v w, u ≠ v → R u w → R v w → u ∈ D → v ∈ D → w ∈ D

omit [Fintype V] in
private theorem inc_nonneg (D : Finset V) (x : V) : 0 ≤ incidence D x := by
  unfold incidence
  split <;> omega

private theorem dom_equiv (R : V → V → Prop) [DecidableRel R] (D : Finset V) :
    dominates R D ↔ ∀ v, 1 ≤ incidence D v +
      ∑ u ∈ univ.filter (R v), incidence D u := by
  constructor
  · intro h v
    rcases h v with hv | ⟨u, hru, hu⟩
    · have hn := sum_nonneg (s := univ.filter (R v)) (f := incidence D)
        (fun x _ => inc_nonneg D x)
      rw [show incidence D v = 1 by simp [incidence, hv]]
      omega
    · have hm : u ∈ univ.filter (R v) := by simp [hru]
      have hs := single_le_sum (f := incidence D)
        (fun x _ => inc_nonneg D x) hm
      have hv := inc_nonneg D v
      rw [show incidence D u = 1 by simp [incidence, hu]] at hs
      omega
  · intro h v
    by_cases hv : v ∈ D
    · exact Or.inl hv
    · right
      by_contra hn
      have hz : ∑ u ∈ univ.filter (R v), incidence D u = 0 := by
        apply sum_eq_zero
        intro u hu
        have hno : u ∉ D := fun huD => hn ⟨u, (mem_filter.mp hu).2, huD⟩
        simp [incidence, hno]
      have hi := h v
      rw [hz] at hi
      simp [incidence, hv] at hi

omit [Fintype V] in
theorem convex_equiv (R : V → V → Prop) (D : Finset V) :
    p3convex R D ↔ ∀ u v w, u ≠ v → R u w → R v w →
      -1 ≤ incidence D w - incidence D u - incidence D v := by
  constructor
  · intro h u v w huv huw hvw
    by_cases hu : u ∈ D <;> by_cases hv : v ∈ D <;> by_cases hw : w ∈ D
    all_goals simp [incidence, hu, hv, hw]
    exact hw (h u v w huv huw hvw hu hv)
  · intro h u v w huv huw hvw hu hv
    by_contra hw
    have hi := h u v w huv huw hvw
    simp [incidence, hu, hv, hw] at hi

theorem ilp_equivalence (R : V → V → Prop) [DecidableRel R] (D : Finset V) :
    (dominates R D ∧ p3convex R D) ↔
    (∀ v, 1 ≤ incidence D v + ∑ u ∈ univ.filter (R v), incidence D u) ∧
    (∀ u v w, u ≠ v → R u w → R v w →
      -1 ≤ incidence D w - incidence D u - incidence D v) := by
  rw [dom_equiv, convex_equiv]

theorem objective (D : Finset V) :
    (∑ v : V, incidence D v) = (D.card : ℤ) := by
  classical
  simp [incidence, ← sum_filter]

#print axioms convex_equiv
#print axioms ilp_equivalence
#print axioms objective
end LeanMathProofs.Range1601_1650.N1603
