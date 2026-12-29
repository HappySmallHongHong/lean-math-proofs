import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Fin

/-! Johnston criticality index: Characterizations of the Deegan–Packel
and Johnston power indices, EJOR (2007), vulnerable coalition critical-player
shares. The incidence matrix here is the critical sets of a nonempty finite
family of vulnerable coalitions; normalization divides by their number.
Unlike Deegan–Packel, coalitions need not be minimal winning. -/
namespace LeanMathProofs.Range1201_1250.N1202
open Finset
structure CriticalFamily (P C : Type) [Fintype C] [Fintype P] [DecidableEq P] where
  critical : C → Finset P
  nonemptyCoalition : ∀ c, (critical c).Nonempty
  hasCoalition : Nonempty C

def share {P C : Type} [Fintype C] [Fintype P] [DecidableEq P]
    (f : CriticalFamily P C) (p : P) (c : C) : ℚ :=
  if p ∈ f.critical c then 1 / (f.critical c).card else 0

def index {P C : Type} [Fintype C] [Fintype P] [DecidableEq P]
    (f : CriticalFamily P C) (p : P) : ℚ :=
  (∑ c, share f p c) / Fintype.card C

theorem share_one {P C : Type} [Fintype C] [Fintype P] [DecidableEq P]
    (f : CriticalFamily P C) (c : C) : ∑ p, share f p c = 1 := by
  classical
  unfold share
  rw [← Finset.sum_filter]
  have hf : Finset.univ.filter (fun p => p ∈ f.critical c) = f.critical c := by ext p; simp
  rw [hf]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hc : ((f.critical c).card : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.card_ne_zero.mpr (f.nonemptyCoalition c))
  field_simp

theorem efficiency {P C : Type} [Fintype C] [Fintype P] [DecidableEq P]
    (f : CriticalFamily P C) : ∑ p, index f p = 1 := by
  classical
  unfold index
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [share_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  letI := f.hasCoalition
  have hc : (Fintype.card C : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact div_self hc

-- A realizable example: voter 0 vetoes all coalitions, and either 1 or 2
-- suffices with 0. Critical sets of winning coalitions {0,1},{0,2},{0,1,2}.
def model : CriticalFamily (Fin 3) (Fin 3) where
  critical c := if c=0 then {0,1} else if c=1 then {0,2} else {0}
  nonemptyCoalition := by intro c; split <;> (try split) <;> simp
  hasCoalition := ⟨0⟩

theorem model_distinct : index model 0 = 2/3 ∧ index model 1 = 1/6 ∧ index model 2 = 1/6 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [index, share, model, Fin.sum_univ_three,h01,h10,h02,h20,h12,h21]

#print axioms share_one
#print axioms efficiency
#print axioms model_distinct
end LeanMathProofs.Range1201_1250.N1202
