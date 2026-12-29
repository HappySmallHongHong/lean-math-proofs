import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Basic
/-! CEMC Fryer 2021 Q3(c). Legal reversal lengths 2..6 are
represented bijectively by Fin 5; the model applies the operations to the
six-number list in the stated order. -/
namespace LeanMathProofs.Range0801_0850.N0837
def initial : List ℕ := [1,2,3,4,5,6]
def reverseFirst (k : Fin 5) (w : List ℕ) : List ℕ :=
  (w.take (k.val+2)).reverse ++ w.drop (k.val+2)
def run : List (Fin 5) → List ℕ → List ℕ
  | [],w => w
  | k::ks,w => run ks (reverseFirst k w)
def Goal (w : List ℕ) : Prop := w.getLast?=some 3

theorem witness : ∃ ops : List (Fin 5), ops.length=2 ∧ Goal (run ops initial) := by
  exact ⟨[1,4],by decide,by unfold Goal initial; decide⟩
theorem zero_bad : ¬ Goal (run [] initial) := by unfold Goal initial; decide
theorem one_bad : ∀ k : Fin 5, ¬ Goal (run [k] initial) := by
  unfold Goal initial
  decide
theorem minimal : ∀ ops : List (Fin 5), ops.length < 2 → ¬ Goal (run ops initial) := by
  intro ops h
  cases ops with
  | nil => exact zero_bad
  | cons k ks =>
    cases ks with
    | nil => exact one_bad k
    | cons j js =>
      simp at h; omega
#print axioms witness
#print axioms minimal
end LeanMathProofs.Range0801_0850.N0837
