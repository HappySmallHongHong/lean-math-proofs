import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Basic
/-! CEMC Fryer 2021 Q3(d). Legal reversal lengths 2..6 are
represented bijectively by Fin 5; the model applies the operations to the
six-number list in the stated order. -/
namespace LeanMathProofs.Range0801_0850.N0838
def initial : List ℕ := [1,2,3,4,5,6]
def reverseFirst (k : Fin 5) (w : List ℕ) : List ℕ :=
  (w.take (k.val+2)).reverse ++ w.drop (k.val+2)
def run : List (Fin 5) → List ℕ → List ℕ
  | [],w => w
  | k::ks,w => run ks (reverseFirst k w)
def Goal (w : List ℕ) : Prop := w.drop 4=[5,4]

theorem witness : ∃ ops : List (Fin 5), ops.length=3 ∧ Goal (run ops initial) := by
  exact ⟨[3,0,4],by decide,by unfold Goal initial; decide⟩
theorem zero_bad : ¬ Goal (run [] initial) := by unfold Goal initial; decide
theorem one_bad : ∀ k : Fin 5, ¬ Goal (run [k] initial) := by
  unfold Goal initial
  decide
theorem two_bad : ∀ k j : Fin 5, ¬ Goal (run [k,j] initial) := by
  unfold Goal initial
  decide
theorem minimal : ∀ ops : List (Fin 5), ops.length < 3 → ¬ Goal (run ops initial) := by
  intro ops h
  cases ops with
  | nil => exact zero_bad
  | cons k ks =>
    cases ks with
    | nil => exact one_bad k
    | cons j js =>
      cases js with
      | nil => exact two_bad k j
      | cons a as => simp at h; omega
#print axioms witness
#print axioms minimal
end LeanMathProofs.Range0801_0850.N0838
