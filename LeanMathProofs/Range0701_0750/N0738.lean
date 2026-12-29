import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
/-! Leite–Martins, Social Abstract Argumentation, IJCAI 2011, Defs.2,5–7.
https://www.cs.cmu.edu/~jmartins/papers/ijcai11.pdf#page=4
Finite argument set, attacker sets and positive/negative vote counts.
Simple product semantics: the probabilistic conorm's negation is the
product of complements, so the fixed-point equation uses that product.
-/
namespace LeanMathProofs.Range0701_0750.N0738
open scoped BigOperators
structure SAF (X : Type*) [DecidableEq X] [Fintype X] where
  attackers : X → Finset X
  positive : X → ℕ
  negative : X → ℕ

noncomputable def support {X : Type*} [DecidableEq X] [Fintype X]
    (F : SAF X) (ε : ℝ) (a : X) : ℝ :=
  if F.positive a = 0 ∧ F.negative a = 0 then 0
  else (F.positive a : ℝ) / ((F.positive a : ℝ) + F.negative a + ε)

structure Model {X : Type*} [DecidableEq X] [Fintype X] (F : SAF X) where
  ε : ℝ
  nonnegE : 0 ≤ ε
  value : X → ℝ
  range : ∀ a, 0 ≤ value a ∧ value a ≤ 1
  fixed : ∀ a, value a = support F ε a * ∏ b ∈ F.attackers a, (1-value b)

theorem supportBounds {X : Type*} [DecidableEq X] [Fintype X]
    (F : SAF X) (ε : ℝ) (he : 0 ≤ ε) (a : X) :
    0 ≤ support F ε a ∧ support F ε a ≤ 1 := by
  unfold support
  split
  · exact ⟨le_rfl,by norm_num⟩
  · have hp : 0 ≤ (F.positive a : ℝ) := by positivity
    have hn : 0 ≤ (F.negative a : ℝ) := by positivity
    refine ⟨div_nonneg hp (by linarith),?_⟩
    by_cases hz : (F.positive a : ℝ) + F.negative a + ε = 0
    · simp [hz]
    · have hpos : 0 < (F.positive a : ℝ) + F.negative a + ε :=
        lt_of_le_of_ne (by linarith) (Ne.symm hz)
      exact (div_le_one hpos).mpr (by linarith)

theorem unattacked {X : Type*} [DecidableEq X] [Fintype X]
    (F : SAF X) (M : Model F) (a : X) (h : F.attackers a = ∅) :
    M.value a = support F M.ε a := by
  simpa [h] using M.fixed a

theorem mutualFormula {X : Type*} [DecidableEq X] [Fintype X]
    (F : SAF X) (M : Model F) (x y : X)
    (h1 : F.attackers x = {y}) (h2 : F.attackers y = {x})
    (hn : 1-support F M.ε x * support F M.ε y ≠ 0) :
    M.value x = support F M.ε x * (1-support F M.ε y) /
      (1-support F M.ε x * support F M.ε y) := by
  have hx := M.fixed x
  have hy := M.fixed y
  rw [h1,Finset.prod_singleton] at hx
  rw [h2,Finset.prod_singleton] at hy
  field_simp [hn]
  calc
    M.value x * (1 - support F M.ε x * support F M.ε y) =
        support F M.ε x * (1-M.value y) -
          support F M.ε x * (support F M.ε y * M.value x) := by rw [← hx]; ring
    _ = support F M.ε x * (1-support F M.ε y) := by rw [hy]; ring

def framework : SAF Bool where
  attackers b := {!b}
  positive b := if b then 2 else 1
  negative b := if b then 0 else 1

noncomputable def model : Model framework where
  ε := 1
  nonnegE := by norm_num
  value b := if b then 4/7 else 1/7
  range := by intro b; cases b <;> norm_num
  fixed := by intro b; cases b <;> norm_num [framework,support]

theorem concrete : model.value true > model.value false := by norm_num [model]
#print axioms supportBounds
#print axioms unattacked
#print axioms mutualFormula
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0701_0750.N0738
