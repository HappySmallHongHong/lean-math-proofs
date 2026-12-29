import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Ziarko variable precision rough sets (JCSS 46, 1993, 39–59); explicit
formulas as restated in Definition 8 of "A Variable Precision Covering-Based
Rough Set Model Based on Functions" (2014), PMC4142164. Finite granule
partition represented by its member sets. -/
namespace LeanMathProofs.Range1201_1250.N1221
noncomputable section
structure Granules (α : Type) [DecidableEq α] where
  cell : α → Finset α
  self_mem : ∀ a, a ∈ cell a
  same_cell : ∀ a b, b ∈ cell a → cell b = cell a

structure Precision where
  beta : ℝ
  nonneg : 0 ≤ beta
  small : beta < 1/2

def error {α : Type} [DecidableEq α] (g : Granules α) (X : Finset α) (a : α) : ℝ :=
  1 - ((g.cell a ∩ X).card : ℝ)/(g.cell a).card

def lower {α : Type} [DecidableEq α] (g : Granules α) (p : Precision)
    (X : Finset α) (a : α) : Prop := error g X a ≤ p.beta

def upper {α : Type} [DecidableEq α] (g : Granules α) (p : Precision)
    (X : Finset α) (a : α) : Prop := error g X a < 1-p.beta

theorem nested {α : Type} [DecidableEq α] (g : Granules α) (p : Precision)
    (X : Finset α) (a : α) : lower g p X a → upper g p X a := by
  unfold lower upper
  intro h
  linarith [p.small]

theorem precision_tradeoff {α : Type} [DecidableEq α] (g : Granules α)
    (p q : Precision) (hpq : p.beta ≤ q.beta) (X : Finset α) (a : α) :
    (lower g p X a → lower g q X a) ∧ (upper g q X a → upper g p X a) := by
  unfold lower upper
  constructor <;> intro h <;> linarith

def model : Granules (Fin 3) where
  cell := fun _ => {0,1,2}
  self_mem := by decide
  same_cell := by intros; rfl
def precisionModel : Precision := ⟨1/3,by norm_num,by norm_num⟩

theorem lower_not_exact : lower model precisionModel ({0,1} : Finset (Fin 3)) 2 ∧
    (2 : Fin 3) ∉ ({0,1} : Finset (Fin 3)) := by
  have hc : ({0,1,2} : Finset (Fin 3)).card = 3 := by decide
  have hi : (({0,1,2} : Finset (Fin 3)) ∩ {0,1}).card = 2 := by decide
  constructor
  · unfold lower error model precisionModel
    rw [show (({0,1,2} : Finset (Fin 3)) ∩ {0,1}).card = 2 from hi, hc]
    norm_num
  · decide

#print axioms nested
#print axioms precision_tradeoff
#print axioms lower_not_exact
end
end LeanMathProofs.Range1201_1250.N1221
