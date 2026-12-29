import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! Ferro–Stephenson (2011), symmetric extremal dependence index,
equation (2), hit/false-alarm probabilities strictly between 0 and 1.
Deterministic score properties only. -/
namespace LeanMathProofs.Range1351_1400.N1364
noncomputable def denom (h f : ℝ) := Real.log f+Real.log h+Real.log (1-f)+Real.log (1-h)
noncomputable def numer (h f : ℝ) := Real.log f-Real.log h-Real.log (1-f)+Real.log (1-h)
noncomputable def sedi (h f : ℝ) := numer h f/denom h f

theorem strict_range {h f : ℝ} (hh : 0<h) (hh' : h<1) (hf : 0<f) (hf' : f<1) :
    -1<sedi h f ∧ sedi h f<1 := by
  have h₁ := Real.log_neg hh hh'
  have h₂ := Real.log_neg hf hf'
  have h₃ := Real.log_neg (show 0<1-h by linarith) (show 1-h<1 by linarith)
  have h₄ := Real.log_neg (show 0<1-f by linarith) (show 1-f<1 by linarith)
  have hd : denom h f<0 := by unfold denom; linarith
  unfold sedi
  constructor
  · apply (lt_div_iff_of_neg hd).2
    unfold numer denom
    linarith
  · apply (div_lt_iff_of_neg hd).2
    unfold numer denom
    linarith

theorem positive_skill {h f : ℝ} (hh : 0<h) (hh' : h<1) (hf : 0<f) (hf' : f<1) (hfh : f<h) :
    0<sedi h f := by
  have h₁ := Real.log_neg hh hh'
  have h₂ := Real.log_neg hf hf'
  have h₃ := Real.log_neg (show 0<1-h by linarith) (show 1-h<1 by linarith)
  have h₄ := Real.log_neg (show 0<1-f by linarith) (show 1-f<1 by linarith)
  have hd : denom h f<0 := by unfold denom; linarith
  have ha := Real.log_lt_log hf hfh
  have hb := Real.log_lt_log (show 0<1-h by linarith) (show 1-h<1-f by linarith)
  have hn : numer h f<0 := by unfold numer; linarith
  exact div_pos_of_neg_of_neg hn hd

theorem complement_symmetry (h f : ℝ) : sedi (1-f) (1-h)=sedi h f := by
  unfold sedi numer denom
  simp only [sub_sub_cancel]
  congr 1 <;> ring

theorem null_skill (h : ℝ) : sedi h h=0 := by
  unfold sedi numer
  ring_nf
#print axioms strict_range
#print axioms positive_skill
#print axioms complement_symmetry
#print axioms null_skill
end LeanMathProofs.Range1351_1400.N1364
