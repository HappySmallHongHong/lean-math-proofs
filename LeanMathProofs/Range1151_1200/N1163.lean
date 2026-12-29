import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-! Alkire & Foster, J Public Economics 95 (2011), 476–487:
equal-weight dual-cutoff identification and adjusted headcount M₀.  The
dimension-specific cutoff has already been applied, yielding binary
deprivation sets. We prove dimensional monotonicity of the censored count
and aggregation across an arbitrary nonempty finite population. -/
namespace LeanMathProofs.Range1151_1200.N1163
noncomputable section
open Finset
structure Survey (P D : Type) [Fintype P] [Fintype D] [DecidableEq D] where
  deprived : P → Finset D
  nonemptyP : Nonempty P
  nonemptyD : Nonempty D
  cutoff : ℕ
  cutoff_pos : 0 < cutoff
  cutoff_le : cutoff ≤ Fintype.card D

def censored (k n : ℕ) : ℕ := if k ≤ n then n else 0

def count {P D : Type} [Fintype P] [Fintype D] [DecidableEq D]
    (s : Survey P D) : ℕ := ∑ p, censored s.cutoff (s.deprived p).card

def adjustedHeadcount {P D : Type} [Fintype P] [Fintype D] [DecidableEq D]
    (s : Survey P D) : ℝ := (count s : ℝ)/(Fintype.card P * Fintype.card D : ℕ)

theorem censored_mono (k a b : ℕ) (h : a ≤ b) : censored k a ≤ censored k b := by
  unfold censored
  split <;> split <;> omega

theorem deprivation_mono {P D : Type} [Fintype P] [Fintype D] [DecidableEq D]
    (s t : Survey P D) (hk : s.cutoff = t.cutoff)
    (h : ∀ p, s.deprived p ⊆ t.deprived p) : adjustedHeadcount s ≤ adjustedHeadcount t := by
  unfold adjustedHeadcount count
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Finset.sum_le_sum (fun p _ => by
    rw [hk]
    exact censored_mono _ _ _ (Finset.card_le_card (h p))))

def sample : Survey (Fin 2) (Fin 2) where
  deprived p := if p=0 then {0,1} else {0}
  nonemptyP := ⟨0⟩
  nonemptyD := ⟨0⟩
  cutoff := 2
  cutoff_pos := by decide
  cutoff_le := by decide

theorem model_joint_deprivation : count sample = 2 := by
  norm_num [count, sample, censored, Fin.sum_univ_two]

#print axioms censored_mono
#print axioms deprivation_mono
#print axioms model_joint_deprivation
end
end LeanMathProofs.Range1151_1200.N1163
