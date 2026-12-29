import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Deterministic-input noisy-AND cognitive diagnosis. von Davier,
"The Log-Linear Cognitive Diagnostic Model (LCDM) as a Special Case of the
General Diagnostic Model", ETS Research Report (2014), section DINA:
the item is mastered iff every required skill is mastered, conditional
success is 1-slip or guess. Strict monotone item discrimination assumed. -/
namespace LeanMathProofs.Range1151_1200.N1181
noncomputable section
structure Item (S : Type) [DecidableEq S] where
  required : Finset S
  guess : ℝ
  slip : ℝ
  guess_nonneg : 0 ≤ guess
  slip_nonneg : 0 ≤ slip
  informative : guess + slip < 1

def success {S : Type} [DecidableEq S] (j : Item S) (mastered : Finset S) : ℝ :=
  if j.required ⊆ mastered then 1-j.slip else j.guess

theorem monotone_mastery {S : Type} [DecidableEq S] (j : Item S)
    (a b : Finset S) (hab : a ⊆ b) : success j a ≤ success j b := by
  unfold success
  split <;> split
  · rfl
  · rename_i ha hb
    exact False.elim (hb (ha.trans hab))
  · linarith [j.informative]
  · rfl

theorem strict_iff {S : Type} [DecidableEq S] (j : Item S)
    (a b : Finset S) :
    success j a < success j b ↔ ¬ j.required ⊆ a ∧ j.required ⊆ b := by
  unfold success
  split <;> split <;> simp_all
  all_goals linarith [j.informative]

def model : Item (Fin 2) := ⟨{0,1},1/5,1/10,by norm_num,by norm_num,by norm_num⟩
theorem model_conjunctive :
    success model {0} = 1/5 ∧ success model {1} = 1/5 ∧ success model {0,1} = 9/10 := by
  have h0 : ¬ ({0,1} : Finset (Fin 2)) ⊆ {0} := by decide
  have h1 : ¬ ({0,1} : Finset (Fin 2)) ⊆ {1} := by decide
  norm_num [success,model,h0,h1]

#print axioms monotone_mastery
#print axioms strict_iff
#print axioms model_conjunctive
end
end LeanMathProofs.Range1151_1200.N1181
