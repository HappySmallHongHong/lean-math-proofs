import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
namespace LeanMathProofs.Range0851_0900.N0883
/-- Names and occupations in order Baker, Carpenter, Driver, Plumber. -/
abbrev Assignment := Fin 4 → Fin 4
def valid (f : Assignment) : Prop := Function.Injective f ∧ ∀ i, f i≠i
def statements (f : Assignment) : List Bool :=
  [f 0 == 3,f 2 == 0,f 1 != 3,f 3 != 1]
def truths (f : Assignment) : ℕ := (statements f).count true

def Possible (k : Fin 5) (who : Fin 4) : Prop :=
  ∃ f : Assignment, valid f ∧ truths f=k.val ∧ f who=2

instance (f : Assignment) : Decidable (valid f) := by
  unfold valid
  infer_instance

instance (k : Fin 5) (w : Fin 4) : Decidable (Possible k w) := by
  unfold Possible
  infer_instance

/-- The missing number of true claims must be 1 for the driver to be uniquely identifiable. -/
theorem all_possibilities :
    ∀ k : Fin 5, ∀ w : Fin 4,
      Possible k w ↔ (k=1 ∧ w=0) ∨ ((k=2 ∨ k=3) ∧ (w=1 ∨ w=3)) := by decide +kernel

theorem unique_driver (k : Fin 5) (w : Fin 4) :
    (Possible k w ∧ ∀ v, Possible k v → v=w) ↔ k=1 ∧ w=0 := by
  have h : ∀ k : Fin 5, ∀ w : Fin 4,
      (Possible k w ∧ ∀ v, Possible k v → v=w) ↔ k=1 ∧ w=0 := by
    intro k w
    simp only [all_possibilities]
    fin_cases k <;> fin_cases w <;> decide +kernel
  exact h k w
#print axioms all_possibilities
#print axioms unique_driver
end LeanMathProofs.Range0851_0900.N0883
