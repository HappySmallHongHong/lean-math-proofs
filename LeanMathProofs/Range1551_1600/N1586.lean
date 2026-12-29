import Mathlib

namespace LeanMathProofs.Range1551_1600.N1586

abbrev Cell := Fin 3 × Fin 3 × Fin 3

def outside (i : Fin 3) : ℕ := if i = 1 then 0 else 1
def exposed (p : Cell) : ℕ := outside p.1 + outside p.2.1 + outside p.2.2

def deficiency (p : Cell) : ℕ := 2-exposed p

def redArea (r : Finset Cell) : ℕ := ∑ p ∈ r, exposed p

theorem lower (r : Finset Cell) (h : r.card=10) : 12 ≤ redArea r := by
  have a : (∑ p ∈ r, (2:ℕ)) ≤ ∑ p ∈ r, (exposed p + deficiency p) := by
    apply Finset.sum_le_sum
    intro i _
    unfold deficiency
    omega
  have b : (∑ p ∈ r, deficiency p) ≤ ∑ p ∈ (Finset.univ : Finset Cell), deficiency p :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ r) (by intros; omega)
  have c : (∑ p ∈ (Finset.univ : Finset Cell), deficiency p) = 8 := by decide
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, h] at a
  unfold redArea
  omega

def witness : Finset Cell :=
  {(1,1,1),(0,1,1),(2,1,1),(1,0,1),(1,2,1),(1,1,0),(1,1,2),
   (0,0,1),(0,2,1),(2,0,1)}

theorem attained : witness.card=10 ∧ redArea witness=12 := by decide

/-- The remaining 17 locations can be divided into the specified blue and yellow cells. -/
def blue : Finset Cell :=
  {(0,1,0),(0,1,2),(1,0,0),(1,0,2),(1,2,0),(1,2,2),(2,1,0),(2,1,2),(2,2,1)}

def yellow : Finset Cell := Finset.univ \ (witness ∪ blue)

theorem full_coloring : Disjoint witness blue ∧
    yellow.card=8 ∧ blue.card=9 ∧ witness.card=10 ∧
    witness ∪ blue ∪ yellow = Finset.univ := by decide

#print axioms full_coloring
#print axioms lower
#print axioms attained

end LeanMathProofs.Range1551_1600.N1586
