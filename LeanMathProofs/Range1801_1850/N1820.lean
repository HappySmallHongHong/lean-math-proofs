import Mathlib

/- HurwiczCrossing — Ellsberg 1961 text/context/influence 2024 Hurwicz index formula
Hurwicz optimism-index crossing for two actions with ordered minimum/maximum endpoints, exact threshold in (0,1), preference reversal and concrete payoffs.
https://link.springer.com/article/10.1007/s10203-024-00437-1 -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1801_1850.N1820
def score (a b t : ℝ) := (1-t)*a+t*b
def threshold (a b c d : ℝ) := (c-a)/(b-d+c-a)
theorem interior (a b c d : ℝ) (hac : a<c) (hdb : d<b) :
 0<threshold a b c d ∧ threshold a b c d<1 := by
 have h : 0<b-d+c-a := by linarith
 unfold threshold
 exact ⟨div_pos (sub_pos.mpr hac) h,(div_lt_iff₀ h).2 (by linarith)⟩
theorem gap (a b c d t : ℝ) (hac : a<c) (hdb : d<b) :
 score a b t-score c d t=(b-d+c-a)*(t-threshold a b c d) := by
 have h : b-d+c-a≠0 := by linarith
 unfold score threshold; field_simp; ring
theorem switch (a b c d t : ℝ) (hac : a<c) (hdb : d<b) :
 (score a b t<score c d t ↔ t<threshold a b c d) ∧
 (score a b t=score c d t ↔ t=threshold a b c d) ∧
 (score c d t<score a b t ↔ threshold a b c d<t) := by
 have h : 0<b-d+c-a := by linarith
 have hg := gap a b c d t hac hdb
 constructor
 · constructor
   · intro hh; by_contra! hn; have := mul_nonneg h.le (sub_nonneg.mpr hn); linarith
   · intro hh; have := mul_neg_of_pos_of_neg h (sub_neg.mpr hh); linarith
 constructor
 · constructor
   · intro hh
     have he : (b-d+c-a)*(t-threshold a b c d)=0 := by linarith
     exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (ne_of_gt h))
   · intro hh; subst t; simp at hg; linarith
 · constructor
   · intro hh; by_contra hn; have hle : t≤threshold a b c d := le_of_not_gt hn; have := mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos.mpr hle); linarith
   · intro hh; have := mul_pos h (sub_pos.mpr hh); linarith
theorem witness : threshold 0 10 4 6=1/2 ∧ score 0 10 (1/4)<score 4 6 (1/4) ∧
 score 4 6 (3/4)<score 0 10 (3/4) := by norm_num [threshold,score]
#print axioms interior
#print axioms gap
#print axioms switch
#print axioms witness
end LeanMathProofs.Range1801_1850.N1820
