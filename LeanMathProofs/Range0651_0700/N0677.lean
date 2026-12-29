import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace LeanMathProofs.Range0651_0700.N0677
variable {α : Type*}
def BT2 (B : α → α → α → Prop) := ∀ a b c, B a b c → B a a b
def BT3 (B : α → α → α → Prop) := ∀ a b c, B a b c → B a c b → b = c
def BTW (B : α → α → α → Prop) := ∀ a b, B a b a → a = b
def C (B : α → α → α → Prop) :=
  ∀ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c → B a b c → ¬ B a c b
def IsWeak (B : α → α → α → Prop) :=
  Nonempty α ∧ (∀ a, B a a a) ∧ (∀ a b c, B a b c → B c b a) ∧ BT2 B ∧ BTW B

-- Proposition 3.4, Düntsch–Gruszczyński–Menchón.
theorem bt3_iff (B : α → α → α → Prop) (h2 : BT2 B) :
    BT3 B ↔ BTW B ∧ C B := by
  constructor
  · intro h
    constructor
    · intro a b hab
      exact (h a b a hab (h2 a b a hab)).symm
    · intro a b c hd hab hac
      exact hd.2.2 (h a b c hab hac)
  · rintro ⟨hw, hc⟩ a b c hab hac
    by_contra hbc
    by_cases e : a = b
    · subst b
      exact hbc (hw a c hac)
    · by_cases f : a = c
      · subst c
        exact hbc (hw a b hab).symm
      · exact hc a b c ⟨e, f, hbc⟩ hab hac

def exampleB (a b c : Fin 3) : Prop :=
  a = b ∨ b = c ∨
  (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨
  (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 2 ∧ c = 0)

theorem example_weak : IsWeak exampleB := by
  refine ⟨⟨0⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold exampleB; decide
  · intro a; fin_cases a <;> unfold exampleB <;> decide
  · intro a; fin_cases a <;> unfold exampleB <;> decide
  · unfold BTW exampleB; decide

theorem example_not_bt3 : ¬ BT3 exampleB := by
  unfold BT3 exampleB
  decide

#print axioms bt3_iff
#print axioms example_weak
#print axioms example_not_bt3
end LeanMathProofs.Range0651_0700.N0677
