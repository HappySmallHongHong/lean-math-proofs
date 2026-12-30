import Mathlib

/- DinkelbachFiniteRoot — arXiv2510.26257 p2 Eq1
Exactly two options with positive denominators, Dinkelbach minimization sign orientation; unique root, strict brackets, downward iteration when current ratio is above optimum and chosen residual maximizes.
https://arxiv.org/pdf/2510.26257 -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1801_1850.N1811
def residual (a b t : ℝ) := -a+t*b
def score (a b c d t : ℝ) := max (residual a b t) (residual c d t)
def optimum (a b c d : ℝ) := min (a/b) (c/d)
theorem residual_sign (a b t : ℝ) (hb : 0<b) :
 (residual a b t < 0 ↔ t<a/b) ∧ (0<residual a b t ↔ a/b<t) ∧
 (residual a b t = 0 ↔ t=a/b) := by
 unfold residual
 constructor
 · rw [lt_div_iff₀ hb]; constructor <;> intro h <;> linarith
 constructor
 · rw [div_lt_iff₀ hb]; constructor <;> intro h <;> linarith
 · rw [eq_div_iff (ne_of_gt hb)]; constructor <;> intro h <;> linarith
theorem sign_bracket (a b c d t : ℝ) (hb : 0<b) (hd : 0<d) :
 (score a b c d t < 0 ↔ t<optimum a b c d) ∧
 (0<score a b c d t ↔ optimum a b c d<t) := by
 unfold score optimum
 rw [max_lt_iff,lt_min_iff,(residual_sign a b t hb).1,(residual_sign c d t hd).1]
 rw [lt_max_iff,min_lt_iff,(residual_sign a b t hb).2.1,(residual_sign c d t hd).2.1]
 exact ⟨Iff.rfl,Iff.rfl⟩
theorem unique_root (a b c d t : ℝ) (hb : 0<b) (hd : 0<d) :
 score a b c d t = 0 ↔ t=optimum a b c d := by
 have h := sign_bracket a b c d t hb hd
 constructor
 · intro hs
   rcases lt_trichotomy t (optimum a b c d) with hlt|heq|hgt
   · have := h.1.mpr hlt; linarith
   · exact heq
   · have := h.2.mpr hgt; linarith
 · intro ht
   rcases lt_trichotomy (score a b c d t) 0 with hs|hs|hs
   · have := h.1.mp hs; linarith
   · exact hs
   · have := h.2.mp hs; linarith
theorem iterate_decreases (a b c d t : ℝ) (hb : 0<b) (hd : 0<d)
 (ht : optimum a b c d<t) (hwin : residual c d t ≤ residual a b t) :
 optimum a b c d ≤ a/b ∧ a/b<t := by
 have hh := (sign_bracket a b c d t hb hd).2.mpr ht
 unfold score at hh; rw [max_eq_left hwin] at hh
 exact ⟨min_le_left ..,(residual_sign a b t hb).2.1.mp hh⟩
theorem witness : optimum 2 3 3 2 = 2/3 ∧ score 2 3 3 2 (2/3)=0 := by norm_num [optimum,score,residual,max_def,min_def]
#print axioms residual_sign
#print axioms sign_bracket
#print axioms unique_root
#print axioms iterate_decreases
#print axioms witness
end LeanMathProofs.Range1801_1850.N1811
