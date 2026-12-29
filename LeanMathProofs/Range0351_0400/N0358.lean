import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
namespace LeanMathProofs.Range0351_0400.N0358
private theorem mod2_check : ∀ x y z : ZMod 2, x*y+y*z+z*x=0 →
    (x=0∧y=0)∨(y=0∧z=0)∨(z=0∧x=0) := by decide +kernel
theorem parity (a b c : ℤ) (h : a*b+b*c+c*a=0) :
    (2∣a∧2∣b)∨(2∣b∧2∣c)∨(2∣c∧2∣a) := by
  have h' := congrArg (fun x:ℤ => (x:ZMod 2)) h
  push_cast at h'
  have hh := mod2_check a b c h'
  change (((2:ℕ):ℤ)∣a∧((2:ℕ):ℤ)∣b)∨(((2:ℕ):ℤ)∣b∧((2:ℕ):ℤ)∣c)∨(((2:ℕ):ℤ)∣c∧((2:ℕ):ℤ)∣a)
  simpa only [ZMod.intCast_zmod_eq_zero_iff_dvd] using hh
theorem reciprocal (a b c : ℤ) (ha:a≠0) (hb:b≠0) (hc:c≠0)
    (h : 1/(a:ℚ)+1/(b:ℚ)+1/(c:ℚ)=0) :
    (2∣a∧2∣b)∨(2∣b∧2∣c)∨(2∣c∧2∣a) := by
  have ha' : (a:ℚ)≠0 := by exact_mod_cast ha
  have hb' : (b:ℚ)≠0 := by exact_mod_cast hb
  have hc' : (c:ℚ)≠0 := by exact_mod_cast hc
  field_simp at h
  apply parity
  exact_mod_cast (show (a:ℚ)*b+b*c+c*a=0 by linarith)
end LeanMathProofs.Range0351_0400.N0358
#print axioms LeanMathProofs.Range0351_0400.N0358.parity
#print axioms LeanMathProofs.Range0351_0400.N0358.reciprocal
