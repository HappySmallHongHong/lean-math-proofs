import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
/- Source: https://da.lib.kobe-u.ac.jp/da/kernel/E0001520/E0001520.pdf#page=2
Gähler 2-metric, tetrahedron inequality. Anchored pair-distance
degenerates at the anchor; prove nonseparation, with a finite witness.
-/
namespace LeanMathProofs.Range0101_0150.N0140
structure TM (α : Type) where
  d : α → α → α → ℝ
  nonneg : ∀ x y z, 0 ≤ d x y z
  duplicate : ∀ x y, d x x y = 0
  separating : ∀ x y, x ≠ y → ∃ z, d x y z ≠ 0
  swap : ∀ x y z, d x y z = d y x z
  cycle : ∀ x y z, d x y z = d y z x
  tetra : ∀ x y z a, d x y z ≤ d x y a + d y z a + d z x a
def val (x y z : Fin 3) : ℝ := if x=y ∨ y=z ∨ x=z then 0 else 1
def witness : TM (Fin 3) where
  d := val
  nonneg := by intro x y z; unfold val; split <;> norm_num
  duplicate := by intro x y; simp [val]
  separating := by
    intro x y h
    fin_cases x <;> fin_cases y <;> try contradiction
    · exact ⟨⟨2,by decide⟩,by norm_num [val]⟩
    · exact ⟨⟨1,by decide⟩,by norm_num [val]⟩
    · exact ⟨⟨2,by decide⟩,by norm_num [val]⟩
    · exact ⟨⟨0,by decide⟩,by norm_num [val]⟩
    · exact ⟨⟨1,by decide⟩,by norm_num [val]⟩
    · exact ⟨⟨0,by decide⟩,by norm_num [val]⟩
  swap := by intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [val]
  cycle := by intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [val]
  tetra := by
    intro x y z a
    fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases a <;> norm_num [val]
theorem anchoredDegenerate {α} (M : TM α) (x a : α) : M.d x a a = 0 := by
  rw [M.cycle,M.duplicate]
theorem thirdPoint {α} (M : TM α) (x y : α) (h : x ≠ y) :
    ∃ z, z ≠ x ∧ z ≠ y := by
  obtain ⟨z,hz⟩ := M.separating x y h
  refine ⟨z, ?_, ?_⟩
  · intro e; subst z
    exact hz (by rw [M.cycle, M.cycle y x x, M.duplicate])
  · intro e; subst z
    exact hz (anchoredDegenerate M x y)
theorem anchorCannotSeparate : witness.d 0 1 1 = 0 ∧ (0 : Fin 3) ≠ 1 := by
  constructor
  · simp [witness,val]
  · decide
#print axioms anchoredDegenerate
#print axioms thirdPoint
#print axioms anchorCannotSeparate
#print axioms witness
end LeanMathProofs.Range0101_0150.N0140
