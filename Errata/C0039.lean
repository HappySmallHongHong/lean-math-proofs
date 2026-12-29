import Mathlib.Tactic

/- Yiarayong–Wachirawongsakorn, Heliyon 4(10) (2018) e00863.
Definition 6 Eq.22–23; Theorem 12 Eq.29 p13: μ(y) should be μ(x). -/
namespace LeanMathProofs.Corrections.C0039

def PSRUWithLeft {α : Type*} (op : α→α→α) (one : α) : Prop :=
  (∀ x, op x one = one) ∧
  (∀ x y z, op x (op y z) = op y (op x z)) ∧
  (∀ x, op one x = x)

def FuzzyFilter {α : Type*} (op : α→α→α) (one : α) (μ : α→ℝ) : Prop :=
  (∀ x, μ x ≤ μ one) ∧
  (∀ x y, min (μ (op x y)) (μ x) ≤ μ y)

def Printed {α : Type*} (op : α→α→α) (one : α) (μ : α→ℝ) : Prop :=
  (∀ x, μ x ≤ μ one) ∧
  (∀ x y z, min (μ (op x (op y z))) (μ y) ≤ μ (op y z))

def Repaired {α : Type*} (op : α→α→α) (one : α) (μ : α→ℝ) : Prop :=
  (∀ x, μ x ≤ μ one) ∧
  (∀ x y z, min (μ (op x (op y z))) (μ x) ≤ μ (op y z))

theorem repaired_equivalence {α : Type*} (op : α→α→α) (one : α) (μ : α→ℝ)
    (h : PSRUWithLeft op one) : FuzzyFilter op one μ ↔ Repaired op one μ := by
  constructor
  · rintro ⟨ht,hf⟩
    exact ⟨ht, fun x y z => hf x (op y z)⟩
  · rintro ⟨ht,hf⟩
    refine ⟨ht, ?_⟩
    intro x z
    simpa [h.2.2 z] using hf x one z

def implication (x y : Bool) := (!x) || y
def membership (x : Bool) : ℝ := if x then 1 else 0

theorem boolean_left_model : PSRUWithLeft implication true := by unfold PSRUWithLeft; decide

theorem boolean_fuzzy_filter :
    (∀ x, 0 ≤ membership x ∧ membership x ≤ 1) ∧
    FuzzyFilter implication true membership := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    cases x <;> norm_num [membership]
  · intro x
    cases x <;> norm_num [membership]
  · intro x y
    cases x <;> cases y <;> norm_num [membership,implication]

theorem printed_failure : ¬ Printed implication true membership := by
  intro h
  have hh := h.2 false true false
  norm_num [membership,implication] at hh

theorem exact_counterexample :
    PSRUWithLeft implication true ∧
    (∀ x, 0 ≤ membership x ∧ membership x ≤ 1) ∧
    FuzzyFilter implication true membership ∧
    ¬ Printed implication true membership :=
  ⟨boolean_left_model,boolean_fuzzy_filter.1,boolean_fuzzy_filter.2,printed_failure⟩

#print axioms repaired_equivalence
#print axioms boolean_left_model
#print axioms boolean_fuzzy_filter
#print axioms printed_failure
#print axioms exact_counterexample
end LeanMathProofs.Corrections.C0039
