import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
open scoped BigOperators

/-! Delacrétaz, Size matters in matching, author manuscript Jan 2019,
https://daviddelacretaz.net/wp-content/uploads/2019/01/DDelacretaz-SMMS-Jan19.pdf
p13 Axiom 1, on a finite feasible allocation with each agent assigned an
object, strict preferences and object priorities and agent sizes 1 or 2. -/
namespace LeanMathProofs.Range0951_1000.N1000

structure Matching (A O : Type*) [Fintype A] [DecidableEq O] where
  size : A → ℕ
  size_range : ∀ i, size i=1 ∨ size i=2
  assigned : A → O
  capacity : O → ℕ
  feasible : ∀ o, ∑ i ∈ Finset.univ.filter (fun i => assigned i=o), size i ≤ capacity o
  prefers : A → O → O → Prop
  prefIrrefl : ∀ i o, ¬ prefers i o o
  prefTrans : ∀ i o p q, prefers i o p → prefers i p q → prefers i o q
  priority : O → A → A → Prop
  priorityIrrefl : ∀ o i, ¬ priority o i i
  priorityTrans : ∀ o i j k, priority o i j → priority o j k → priority o i k

def envy {A O : Type*} [Fintype A] [DecidableEq O]
    (M : Matching A O) (i j : A) : Prop :=
  M.prefers i (M.assigned j) (M.assigned i) ∧
  M.priority (M.assigned j) i j

def fair {A O : Type*} [Fintype A] [DecidableEq O] (M : Matching A O) : Prop :=
  ∀ i j, envy M i j → M.size j < M.size i

theorem characterize {A O : Type*} [Fintype A] [DecidableEq O]
    (M : Matching A O) :
    fair M ↔ (∀ i j, M.size i=1 → ¬ envy M i j) ∧
      (∀ i j, M.size j=2 → ¬ envy M i j) := by
  constructor
  · intro h
    exact ⟨fun i j e en => by
      have hh := h i j en
      rcases M.size_range j with hj|hj <;> omega,
      fun i j e en => by
        have hh := h i j en
        rcases M.size_range i with hi|hi <;> omega⟩
  · rintro ⟨h,k⟩ i j en
    rcases M.size_range i with hi|hi
    · exact False.elim (h i j hi en)
    rcases M.size_range j with hj|hj
    · omega
    · exact False.elim (k i j hj en)

theorem noTwoStep {A O : Type*} [Fintype A] [DecidableEq O]
    (M : Matching A O) (h : fair M) {i j k : A} :
    envy M i j → ¬ envy M j k := by
  intro h1 h2
  have h' := h i j h1
  have h'' := h j k h2
  rcases M.size_range i with hi|hi <;>
    rcases M.size_range j with hj|hj <;>
    rcases M.size_range k with hk|hk <;> omega

def model : Matching Bool Bool where
  size x := if x then 2 else 1
  size_range x := by cases x <;> decide
  assigned := id
  capacity x := if x then 2 else 1
  feasible o := by cases o <;> decide
  prefers i o p := i=true ∧ o=false ∧ p=true
  prefIrrefl i o := by cases i <;> cases o <;> decide
  prefTrans i o p q := by cases i <;> cases o <;> cases p <;> cases q <;> decide
  priority _ x y := x=true ∧ y=false
  priorityIrrefl o i := by cases i <;> decide
  priorityTrans o i j k := by cases i <;> cases j <;> cases k <;> decide

theorem modelFair : fair model := by
  intro i j; cases i <;> cases j <;> simp [envy,model]

theorem modelEnvy : envy model true false := by simp [envy,model]
theorem notOrdinaryEnvyFree : ¬ ∀ i j, ¬ envy model i j :=
  fun h => h true false modelEnvy
#print axioms characterize
#print axioms noTwoStep
#print axioms model
#print axioms modelFair
#print axioms modelEnvy
#print axioms notOrdinaryEnvyFree
end LeanMathProofs.Range0951_1000.N1000
