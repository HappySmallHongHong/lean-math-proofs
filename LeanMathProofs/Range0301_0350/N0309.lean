import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite-event quantum measure, Sorkin's grade-two sum rule,
https://www2.perimeterinstitute.ca/personal/rsorkin/some.papers/153.measure.q.measure.pdf .
Here the event algebra is the full powerset; no ordinary additivity is assumed.
-/
namespace LeanMathProofs.Range0301_0350.N0309
open Set
open scoped Classical

structure QMeasure (X : Type) where
  μ : Set X → ℝ
  empty : μ ∅ = 0
  pos : ∀ a, 0 ≤ μ a
  gradeTwo : ∀ a b c : Set X, Disjoint a b → Disjoint a c → Disjoint b c →
    μ (a ∪ b ∪ c) = μ (a ∪ b) + μ (a ∪ c) + μ (b ∪ c) - μ a - μ b - μ c

variable {X : Type} (Q : QMeasure X)
theorem fourWay (a b c d : Set X)
    (hab : Disjoint a b) (hac : Disjoint a c) (had : Disjoint a d)
    (hbc : Disjoint b c) (hbd : Disjoint b d) (hcd : Disjoint c d) :
    Q.μ (a ∪ b ∪ c ∪ d) =
      Q.μ (a ∪ b) + Q.μ (a ∪ c) + Q.μ (a ∪ d) +
      Q.μ (b ∪ c) + Q.μ (b ∪ d) + Q.μ (c ∪ d) -
      2 * (Q.μ a + Q.μ b + Q.μ c + Q.μ d) := by
  have h1 := Q.gradeTwo (a ∪ b) c d (disjoint_union_left.mpr ⟨hac,hbc⟩)
    (disjoint_union_left.mpr ⟨had,hbd⟩) hcd
  rw [Q.gradeTwo a b c hab hac hbc, Q.gradeTwo a b d hab had hbd] at h1
  linarith

noncomputable def model : QMeasure Unit where
  μ := fun a => if () ∈ a then 1 else 0
  empty := by simp
  pos := by intro a; split <;> try norm_num
  gradeTwo := by
    classical
    intro a b c hab hac hbc
    have hab' : ¬ (() ∈ a ∧ () ∈ b) := by
      intro h; exact Set.disjoint_left.mp hab h.1 h.2
    have hac' : ¬ (() ∈ a ∧ () ∈ c) := by
      intro h; exact Set.disjoint_left.mp hac h.1 h.2
    have hbc' : ¬ (() ∈ b ∧ () ∈ c) := by
      intro h; exact Set.disjoint_left.mp hbc h.1 h.2
    by_cases ha : () ∈ a <;> by_cases hb : () ∈ b <;> by_cases hc : () ∈ c <;>
      simp_all

noncomputable def interferenceModel : QMeasure Bool where
  μ := fun a => if true ∈ a then (if false ∈ a then 1 else 1/4)
    else (if false ∈ a then 1/4 else 0)
  empty := by simp
  pos := by intro a; split <;> split <;> norm_num
  gradeTwo := by
    classical
    intro a b c hab hac hbc
    have t1 : ¬ (true ∈ a ∧ true ∈ b) := fun h => Set.disjoint_left.mp hab h.1 h.2
    have t2 : ¬ (true ∈ a ∧ true ∈ c) := fun h => Set.disjoint_left.mp hac h.1 h.2
    have t3 : ¬ (true ∈ b ∧ true ∈ c) := fun h => Set.disjoint_left.mp hbc h.1 h.2
    have f1 : ¬ (false ∈ a ∧ false ∈ b) := fun h => Set.disjoint_left.mp hab h.1 h.2
    have f2 : ¬ (false ∈ a ∧ false ∈ c) := fun h => Set.disjoint_left.mp hac h.1 h.2
    have f3 : ¬ (false ∈ b ∧ false ∈ c) := fun h => Set.disjoint_left.mp hbc h.1 h.2
    by_cases at' : true ∈ a <;> by_cases bt : true ∈ b <;> by_cases ct : true ∈ c <;>
      by_cases af : false ∈ a <;> by_cases bf : false ∈ b <;> by_cases cf : false ∈ c <;>
      simp_all <;> norm_num

theorem nonadditive : interferenceModel.μ ({true} ∪ {false}) ≠
    interferenceModel.μ {true} + interferenceModel.μ {false} := by
  norm_num [interferenceModel]

#print axioms interferenceModel
#print axioms nonadditive
#print axioms fourWay
#print axioms model
end LeanMathProofs.Range0301_0350.N0309
