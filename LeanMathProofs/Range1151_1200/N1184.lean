import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.NormNum

/-! Roy ELECTRE I concordance and no-veto test, as summarized by Greco et al.,
"Fifty years of multiple criteria decision analysis" (2024), ELECTRE methods.
Precisely the three equal-weight criteria, 2/3 concordance threshold, constant
nonnegative veto, integer-performance specialization. -/
namespace LeanMathProofs.Range1151_1200.N1184
structure Rule where
  veto : ℕ

def count (a b : Fin 3 → ℕ) : ℕ :=
  (if b 0 ≤ a 0 then 1 else 0) + (if b 1 ≤ a 1 then 1 else 0) +
    (if b 2 ≤ a 2 then 1 else 0)

def outranks (r : Rule) (a b : Fin 3 → ℕ) : Prop :=
  2 ≤ count a b ∧ ∀ i, b i ≤ a i + r.veto

theorem pareto (r : Rule) (a b : Fin 3 → ℕ) (h : ∀ i, b i ≤ a i) :
    outranks r a b := by
  constructor
  · simp [count, h]
  · intro i
    exact le_trans (h i) (Nat.le_add_right _ _)

def a : Fin 3 → ℕ := fun i => if i=0 then 2 else if i=1 then 1 else 0
def b : Fin 3 → ℕ := fun i => if i=0 then 0 else if i=1 then 2 else 1
def c : Fin 3 → ℕ := fun i => if i=0 then 1 else if i=1 then 0 else 2
def r : Rule := ⟨2⟩

theorem nontransitive_cycle :
    outranks r b a ∧ outranks r c b ∧ outranks r a c ∧ ¬ outranks r a b := by
  unfold outranks
  decide

theorem veto_changes_result : ¬ outranks ⟨1⟩ b a ∧ 2 ≤ count b a := by
  unfold outranks
  decide

#print axioms pareto
#print axioms nontransitive_cycle
#print axioms veto_changes_result
end LeanMathProofs.Range1151_1200.N1184
