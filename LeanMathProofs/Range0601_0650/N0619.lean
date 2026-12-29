import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/- J. S. Ume, MIA 5 (2002), 693–696, Lemma 1, p.693.
   https://files.ele-math.com/articles/mia-05-69.pdf -/
namespace LeanMathProofs.Range0601_0650.N0619
open Real
theorem solution (a b c d x : ℝ) (ha : 1<a) (hc : 1<c)
    (hb : 0<b) (hb1 : b<1) (hd : 0<d) (_hd1 : d<1)
    (_hab1 : a*b≤1) (hs : 2<c+d) (hprod : 1≤a^(c-1)*(a*b)^d) (hx : 0≤x) :
    1<(c-1)*a^x+d*(a*b)^x := by
  have ha0 : 0<a := by linarith
  have hab : 0<a*b := mul_pos ha0 hb
  have hlog := log_nonneg hprod
  rw [log_mul (rpow_pos_of_pos ha0 _).ne' (rpow_pos_of_pos hab _).ne',
    log_rpow ha0, log_rpow hab] at hlog
  have H1 := Real.add_one_le_exp (log a*x)
  have H2 := Real.add_one_le_exp (log (a*b)*x)
  rw [← rpow_def_of_pos ha0] at H1
  rw [← rpow_def_of_pos hab] at H2
  have H3 := mul_le_mul_of_nonneg_left H1 (sub_nonneg.mpr hc.le)
  have H4 := mul_le_mul_of_nonneg_left H2 hd.le
  nlinarith [mul_nonneg hlog hx]
#print axioms solution
end LeanMathProofs.Range0601_0650.N0619
