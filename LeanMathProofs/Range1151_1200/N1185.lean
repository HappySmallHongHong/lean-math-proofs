import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Fehr and Schmidt (1999), QJE 114, 817–868, utility equation (1) for
two players, bilateral ultimatum game p. 829: disadvantageous and advantageous
inequality penalties alpha and beta, 0≤beta≤alpha, beta<1. -/
namespace LeanMathProofs.Range1151_1200.N1185
noncomputable section
structure TypeParams where
  alpha : ℝ
  beta : ℝ
  beta_nonneg : 0 ≤ beta
  beta_le_alpha : beta ≤ alpha
  beta_lt_one : beta < 1

def utility (t : TypeParams) (own other : ℝ) :=
  own - t.alpha*max (other-own) 0 - t.beta*max (own-other) 0

theorem accept_low_offer (t : TypeParams) (s : ℝ) (hs : s ≤ 1/2) :
    0 ≤ utility t s (1-s) ↔ t.alpha/(1+2*t.alpha) ≤ s := by
  have ha : 0 ≤ t.alpha := le_trans t.beta_nonneg t.beta_le_alpha
  have hd : 0 < 1 + 2*t.alpha := by linarith
  unfold utility
  rw [max_eq_left (by linarith), max_eq_right (by linarith), mul_zero, sub_zero,
    div_le_iff₀ hd]
  constructor <;> intro h <;> nlinarith

theorem proposer_fairness_threshold (t : TypeParams) (s u : ℝ)
    (hsu : s < u) (hu : u ≤ 1/2) :
    utility t (1-s) s < utility t (1-u) u ↔ 1/2 < t.beta := by
  unfold utility
  rw [max_eq_right (by linarith), max_eq_left (by linarith),
    max_eq_right (by linarith), max_eq_left (by linarith)]
  have hpos : 0 < u-s := sub_pos.mpr hsu
  constructor
  · intro h
    by_contra! hb
    have hm := mul_nonneg (show 0 ≤ 1-2*t.beta by linarith) (le_of_lt hpos)
    nlinarith
  · intro hb
    have hm := mul_pos (show 0 < 2*t.beta-1 by linarith) hpos
    nlinarith

def model : TypeParams := ⟨1,1/4,by norm_num,by norm_num,by norm_num⟩
theorem model_rejects_quarter : utility model (1/4) (3/4) < 0 := by
  norm_num [utility,model,max_def]

#print axioms accept_low_offer
#print axioms proposer_fairness_threshold
#print axioms model_rejects_quarter
end
end LeanMathProofs.Range1151_1200.N1185
