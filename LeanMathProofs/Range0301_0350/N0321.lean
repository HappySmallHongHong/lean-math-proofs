import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Normalized Sugeno lambda measure, finite-event formulation,
https://isprs-archives.copernicus.org/articles/XLII-4-W4/423/2017/ .
Its union law factorizes multiplicatively and yields super/subadditivity.
-/
namespace LeanMathProofs.Range0301_0350.N0321
open Set
open scoped Classical

structure LambdaMeasure (X : Type) where
  param : ℝ
  parameter : -1 < param
  μ : Set X → ℝ
  empty : μ ∅ = 0
  univ : μ univ = 1
  pos : ∀ a, 0 ≤ μ a
  bounded : ∀ a, μ a ≤ 1
  mono : ∀ a b, a ⊆ b → μ a ≤ μ b
  disjUnion : ∀ a b : Set X, Disjoint a b → μ (a ∪ b) = μ a + μ b + param * μ a * μ b

variable {X : Type} (M : LambdaMeasure X)
theorem factor (a b : Set X) (h : Disjoint a b) :
    1 + M.param * M.μ (a ∪ b) = (1 + M.param * M.μ a) * (1 + M.param * M.μ b) := by
  rw [M.disjUnion a b h]
  ring

theorem threeFactor (a b c : Set X) (hab : Disjoint a b) (hac : Disjoint a c)
    (hbc : Disjoint b c) :
    1 + M.param * M.μ (a ∪ b ∪ c) =
      (1 + M.param * M.μ a) * (1 + M.param * M.μ b) * (1 + M.param * M.μ c) := by
  rw [factor M _ _ (disjoint_union_left.mpr ⟨hac,hbc⟩), factor M _ _ hab]

theorem synergy (a b : Set X) (hd : Disjoint a b)
    (h : 0 ≤ M.param) : M.μ a + M.μ b ≤ M.μ (a ∪ b) := by
  rw [M.disjUnion _ _ hd]
  have hp := mul_nonneg (mul_nonneg h (M.pos a)) (M.pos b)
  linarith

noncomputable def model : LambdaMeasure Bool where
  param := 3
  parameter := by norm_num
  μ := fun a => if true ∈ a then (if false ∈ a then 1 else 1/3)
    else (if false ∈ a then 1/3 else 0)
  empty := by simp
  univ := by simp
  pos := by intro a; split <;> split <;> norm_num
  bounded := by intro a; split <;> split <;> norm_num
  mono := by
    classical
    intro a b h
    have ht : true ∈ a → true ∈ b := fun ha => h ha
    have hf : false ∈ a → false ∈ b := fun ha => h ha
    by_cases ha : true ∈ a <;> by_cases hb : false ∈ a <;>
      by_cases hc : true ∈ b <;> by_cases hd : false ∈ b <;>
      simp_all <;> norm_num
  disjUnion := by
    classical
    intro a b h
    have ht : ¬ (true ∈ a ∧ true ∈ b) := fun e => Set.disjoint_left.mp h e.1 e.2
    have hf : ¬ (false ∈ a ∧ false ∈ b) := fun e => Set.disjoint_left.mp h e.1 e.2
    by_cases ha : true ∈ a <;> by_cases hb : false ∈ a <;>
      by_cases hc : true ∈ b <;> by_cases hd : false ∈ b <;>
      simp_all <;> norm_num

theorem nonadditive : model.μ ({true} ∪ {false}) ≠ model.μ {true} + model.μ {false} := by
  norm_num [model]

#print axioms factor
#print axioms threeFactor
#print axioms synergy
#print axioms model
#print axioms nonadditive
end LeanMathProofs.Range0301_0350.N0321
