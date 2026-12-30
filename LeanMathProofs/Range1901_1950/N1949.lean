import Mathlib

/- BreslowEfronTiedFactors — H2O Cox PH ties documentation Efron and Breslow partial likelihood formulas
Abstract positive weights and tied depletion factors (two), Efron/Breslow strict comparison and separate averaged ordered-removal algebra gap, explicit weights. No clinical/hazard inference.
https://h2o-release.s3.amazonaws.com/h2o/rel-wright/2/docs-website/h2o-docs/data-science/algo-params/ties.html -/
namespace LeanMathProofs.Range1901_1950.N1949
noncomputable def B (x y S : ℝ) := x*y/S^2
noncomputable def E (x y S : ℝ) := x*y/(S*(S-(x+y)/2))
noncomputable def Q (x y S : ℝ) := x*y/(2*S)*(1/(S-x)+1/(S-y))
theorem comparison (x y S : ℝ) (hx : 0 < x) (hy : 0 < y) (hs : x+y ≤ S) :
    B x y S < E x y S := by
  have hS : 0 < S := by linarith
  have hD : 0 < S*(S-(x+y)/2) := mul_pos hS (by linarith)
  unfold B E
  apply (div_lt_div_iff₀ (sq_pos_of_pos hS) hD).2
  have h := mul_pos (mul_pos hx hy) (mul_pos hS (show 0 < (x+y)/2 by positivity))
  nlinarith
theorem gap (x y S : ℝ) (hx : 0 < x) (hy : 0 < y) (hs : x+y ≤ S) :
    Q x y S-E x y S=x*y*(x-y)^2/(2*S*(S-x)*(S-y)*(2*S-x-y)) := by
  have hS : S ≠ 0 := by linarith
  have h1 : S-x ≠ 0 := by linarith
  have h2 : S-y ≠ 0 := by linarith
  have h3 : S-(x+y)/2 ≠ 0 := by linarith
  have h4 : 2*S-x-y ≠ 0 := by linarith
  unfold Q E
  rw [show S-(x+y)/2=(2*S-x-y)/2 by ring]
  rw [show S*((2*S-x-y)/2)=S*(2*S-x-y)/2 by ring]
  field_simp [hS,h1,h2,h4]
  ring
theorem witness : B 1 2 6 < E 1 2 6 ∧ E 1 2 6 < Q 1 2 6 := by norm_num [B,E,Q]
theorem gap_nonnegative (x y S : ℝ) (hx : 0 < x) (hy : 0 < y) (hs : x+y ≤ S) :
    E x y S ≤ Q x y S ∧ (E x y S=Q x y S ↔ x=y) := by
  have h := gap x y S hx hy hs
  have hd : 0 < 2*S*(S-x)*(S-y)*(2*S-x-y) := by
    apply mul_pos
    · apply mul_pos
      · apply mul_pos
        · apply mul_pos (by norm_num : (0:ℝ)<2) (by linarith)
        · linarith
      · linarith
    · linarith
  constructor
  · have hn : 0 ≤ x*y*(x-y)^2 := by positivity
    linarith [div_nonneg hn hd.le]
  · constructor
    · intro he
      have hn : x*y*(x-y)^2=0 := (div_eq_zero_iff.mp (show x*y*(x-y)^2/(2*S*(S-x)*(S-y)*(2*S-x-y))=0 by linarith)).resolve_right hd.ne'
      rcases mul_eq_zero.mp hn with hxy|hsq
      · exact False.elim ((mul_ne_zero hx.ne' hy.ne') hxy)
      · nlinarith
    · intro he
      subst x
      rw [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_div] at h
      exact (sub_eq_zero.mp h).symm
#print axioms gap_nonnegative
#print axioms comparison
#print axioms gap
#print axioms witness
end LeanMathProofs.Range1901_1950.N1949
