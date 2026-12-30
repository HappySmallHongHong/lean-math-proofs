import Mathlib

/- HedgesBiasCorrectionRecurrence — Hedges 1981 Distribution Theory for Glass’s Estimator, printed p111 Eq(6e), visually verified source scan
Exact gamma correction c(m) for m>1, positive, recurrence at m+2 and strict increase, m2→4 witness. No unbiasedness/sampling proof.
https://faculty.ucmerced.edu/jvevea/classes/290_21/readings/week%2010/Hedges%201981.pdf -/

namespace LeanMathProofs.Range1751_1800.N1765
noncomputable section
-- Hedges (1981) exact correction for m degrees of freedom (m>1).
def J (m : ℝ) := Real.Gamma (m/2)/(Real.sqrt (m/2)*Real.Gamma ((m-1)/2))
theorem positive (m : ℝ) (hm : 1 < m) : 0 < J m := by
 unfold J
 exact div_pos (Real.Gamma_pos_of_pos (by linarith)) (mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
theorem recurrence (m : ℝ) (hm : 1 < m) :
 J (m+2) = (m/(m-1))*(Real.sqrt (m/2)/Real.sqrt ((m+2)/2))*J m := by
 have hG : 0<Real.Gamma ((m-1)/2) := Real.Gamma_pos_of_pos (by linarith)
 have hS : 0<Real.sqrt (m/2) := Real.sqrt_pos.2 (by linarith)
 have hS' : 0<Real.sqrt ((m+2)/2) := Real.sqrt_pos.2 (by linarith)
 unfold J
 rw [show (m+2)/2=m/2+1 by ring,show (m+2-1)/2=(m-1)/2+1 by ring]
 rw [Real.Gamma_add_one (by linarith : m/2≠0),Real.Gamma_add_one (by linarith : (m-1)/2≠0)]
 rw [show m/2+1=(m+2)/2 by ring]
 field_simp [ne_of_gt hG,ne_of_gt hS,ne_of_gt hS',show m-1≠0 by linarith]
 ring
theorem even_step_increase (m : ℝ) (hm : 1 < m) : J m<J (m+2) := by
 have hm0 : 0 < m := by linarith
 have hs : 0<Real.sqrt (m/2) := Real.sqrt_pos.2 (by linarith)
 have hs' : 0<Real.sqrt ((m+2)/2) := Real.sqrt_pos.2 (by linarith)
 have hs2:=Real.sq_sqrt (show 0 ≤ m/2 by linarith)
 have hs2':=Real.sq_sqrt (show 0 ≤ (m+2)/2 by linarith)
 have hpos := positive m hm
 have hg : (m-1)*Real.sqrt ((m+2)/2)< m*Real.sqrt (m/2) := by
  have hsq : ((m-1)*Real.sqrt ((m+2)/2))^2 < (m*Real.sqrt (m/2))^2 := by
   rw [mul_pow,mul_pow,hs2,hs2']
   nlinarith
  exact (sq_lt_sq₀ (mul_nonneg (by linarith : 0 ≤ m-1) (le_of_lt hs')) (by positivity : 0 ≤ m*Real.sqrt (m/2))).mp hsq
 have hk : 1 < m/(m-1)*(Real.sqrt (m/2)/Real.sqrt ((m+2)/2)) := by
  rw [div_mul_div_comm]
  apply (lt_div_iff₀ (mul_pos (by linarith) hs')).2
  simpa using hg
 rw [recurrence m hm]
 nlinarith [mul_pos (sub_pos.mpr hk) hpos]
theorem witness : 0 < J 2 ∧ J 2<J 4 := by
 exact ⟨positive 2 (by norm_num), by convert even_step_increase 2 (by norm_num) using 1; norm_num⟩
#print axioms positive
#print axioms recurrence
#print axioms even_step_increase
#print axioms witness
end
end LeanMathProofs.Range1751_1800.N1765
