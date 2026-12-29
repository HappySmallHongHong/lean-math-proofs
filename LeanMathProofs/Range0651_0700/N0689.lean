import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic
namespace LeanMathProofs.Range0651_0700.N0689
open Real
structure Magic (a b c x y z p q r S : ℝ) : Prop where
  row1 : log a + log b + log x = S
  row2 : p + log y + log c = S
  row3 : log z + q + r = S
  col1 : log a + p + log z = S
  col2 : log b + log y + q = S
  col3 : log x + log c + r = S
  diag1 : log a + log y + r = S
  diag2 : log x + log y + log z = S
theorem solution (a b c x y z p q r S : ℝ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hm : Magic a b c x y z p q r S) : x*y*z=a^3*(Real.sqrt (b/c))^3 := by
  have hS : S=3*log y := by
    linarith [hm.row1,hm.row2,hm.row3,hm.col1,hm.col2,hm.col3,hm.diag1,hm.diag2]
  have hY : 2*log y=2*log a+log b-log c := by
    linarith [hm.row1,hm.col3,hm.diag1,hS]
  have hLog : log (x*y*z)=3*log y := by
    rw [log_mul (mul_ne_zero hx.ne' hy.ne') hz.ne',log_mul hx.ne' hy.ne']
    linarith [hm.diag2,hS]
  have hxyz : x*y*z=y^3 := by
    have hLog' : log (x*y*z)=log (y^3) := by rw [log_pow]; norm_num; exact hLog
    have hh := congrArg exp hLog'
    rwa [exp_log (by positivity : 0<x*y*z),exp_log (by positivity : 0<y^3)] at hh
  have hbc : 0<b/c := div_pos hb hc
  have hSq : log (y^2)=log (a^2*(b/c)) := by
    rw [log_pow y 2,log_mul (pow_ne_zero _ ha.ne') hbc.ne',log_pow a 2,log_div hb.ne' hc.ne']
    push_cast
    linarith
  have hyy : y^2=a^2*(b/c) := by
    have hh := congrArg exp hSq
    rwa [exp_log (by positivity : 0<y^2), exp_log (by positivity : 0<a^2*(b/c))] at hh
  have hsqrt : (Real.sqrt (b/c))^2=b/c := Real.sq_sqrt hbc.le
  have hprod : y^2=(a*Real.sqrt (b/c))^2 := by rw [mul_pow,hsqrt,hyy]
  have hY' : y=a*Real.sqrt (b/c) := by
    have hP : 0≤a*Real.sqrt (b/c) := by positivity
    nlinarith [hprod, sq_nonneg (y-a*Real.sqrt (b/c))]
  rw [hxyz,hY',mul_pow]
#print axioms solution
end LeanMathProofs.Range0651_0700.N0689
