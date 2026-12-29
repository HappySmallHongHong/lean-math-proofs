import Mathlib
namespace LeanMathProofs.Range1551_1600.N1569

-- Bliemel (1973), Theil's Forecast Accuracy Coefficient: A Clarification,
-- Eqs. (1)-(2). In Euclidean coordinates the common sqrt(sample size) cancels.
noncomputable def UI {E : Type*} [NormedAddCommGroup E] (a p : E) :=
  ‖a-p‖/(‖a‖+‖p‖)
noncomputable def UII {E : Type*} [NormedAddCommGroup E] (a p : E) :=
  ‖a-p‖/‖a‖

theorem boundedI {E : Type*} [NormedAddCommGroup E] (a p : E) (h:0<‖a‖+‖p‖) :
    0≤UI a p ∧ UI a p≤1 := by
  unfold UI
  refine ⟨div_nonneg (norm_nonneg _) h.le,(div_le_iff₀ h).mpr ?_⟩
  simpa using norm_sub_le a p

theorem comparedToNoChange {E : Type*} [NormedAddCommGroup E] (a p : E) (ha:a≠0) :
    UI a 0=1 ∧ UII a 0=1 ∧
      (UII a p>1 ↔ ‖a‖<‖a-p‖) := by
  have hn : 0<‖a‖:=norm_pos_iff.mpr ha
  unfold UI UII
  simp [hn.ne',lt_div_iff₀ hn]

-- Actual changes (1,-1), forecasts (1,1) vs no-change (0,0):
-- Euclidean error of the first forecast is 2 versus sqrt(2).
theorem strictMisrankingWitness :
    (2:ℝ)/(2*Real.sqrt 2)<1 ∧ (2:ℝ)/Real.sqrt 2>1 := by
  have h : 0<Real.sqrt 2:=Real.sqrt_pos.2 (by norm_num)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  constructor
  · apply (div_lt_iff₀ (by positivity : 0<2*Real.sqrt 2)).2
    nlinarith
  · apply (lt_div_iff₀ h).2
    nlinarith

#print axioms boundedI
#print axioms comparedToNoChange
#print axioms strictMisrankingWitness
end LeanMathProofs.Range1551_1600.N1569
