import Mathlib.Data.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-! Gilboa and Schmeidler, Maxmin Expected Utility with Non-Unique Prior (1989),
https://itzhakgilboa.weebly.com/uploads/8/3/6/3/8363317/gilboa_schmeidler_mmeu.pdf
Closed convex set of priors restricted to two states and prior interval [lo,hi].
Its worst expected utility is the minimum of the extreme expectations. -/
noncomputable section
namespace LeanMathProofs.Range1051_1100.N1068
structure Priors where
  lo : ℝ
  hi : ℝ
  lo0 : 0≤lo
  hi1 : hi≤1
  order : lo≤hi
def eu (p x y : ℝ) := p*x+(1-p)*y
def value (P : Priors) (x y : ℝ) := min (eu P.lo x y) (eu P.hi x y)
theorem lowerForAll (P : Priors) (x y p : ℝ) (hp:P.lo≤p) (hq:p≤P.hi) :
    value P x y≤eu p x y := by
  by_cases h : x≤y
  · apply (min_le_right _ _).trans
    unfold eu
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr h)]
  · apply (min_le_left _ _).trans
    unfold eu
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr (le_of_not_ge h))]
theorem certaintyMix (P : Priors) (x y c t : ℝ) (ht:0≤t) :
    value P (t*x+(1-t)*c) (t*y+(1-t)*c) = t*value P x y+(1-t)*c := by
  unfold value eu
  have h1 : P.lo*(t*x+(1-t)*c)+(1-P.lo)*(t*y+(1-t)*c)
      =t*(P.lo*x+(1-P.lo)*y)+(1-t)*c := by ring
  have h2 : P.hi*(t*x+(1-t)*c)+(1-P.hi)*(t*y+(1-t)*c)
      =t*(P.hi*x+(1-P.hi)*y)+(1-t)*c := by ring
  rw [h1,h2]
  by_cases h : P.lo*x+(1-P.lo)*y≤P.hi*x+(1-P.hi)*y
  · rw [min_eq_left h,min_eq_left (by gcongr)]
  · have h' := le_of_not_ge h
    rw [min_eq_right h',min_eq_right (by gcongr)]
theorem uncertaintyAversion (P : Priors) (x y u v t : ℝ) (ht:0≤t) (ht':t≤1) :
    t*value P x y+(1-t)*value P u v ≤
      value P (t*x+(1-t)*u) (t*y+(1-t)*v) := by
  unfold value
  apply le_min
  · have h1:=mul_le_mul_of_nonneg_left (min_le_left (eu P.lo x y) (eu P.hi x y)) ht
    have h2:=mul_le_mul_of_nonneg_left (min_le_left (eu P.lo u v) (eu P.hi u v)) (sub_nonneg.mpr ht')
    have h3 : eu P.lo (t*x+(1-t)*u) (t*y+(1-t)*v)=t*eu P.lo x y+(1-t)*eu P.lo u v := by unfold eu; ring
    rw [h3]; exact add_le_add h1 h2
  · have h1:=mul_le_mul_of_nonneg_left (min_le_right (eu P.lo x y) (eu P.hi x y)) ht
    have h2:=mul_le_mul_of_nonneg_left (min_le_right (eu P.lo u v) (eu P.hi u v)) (sub_nonneg.mpr ht')
    have h3 : eu P.hi (t*x+(1-t)*u) (t*y+(1-t)*v)=t*eu P.hi x y+(1-t)*eu P.hi u v := by unfold eu; ring
    rw [h3]; exact add_le_add h1 h2
def model : Priors := ⟨0,1,by norm_num,by norm_num,by norm_num⟩
theorem ambiguityExample : value model 0 2=0 ∧ value model 2 0=0 ∧ value model 1 1=1 := by
  norm_num [value,eu,model,min_def]
#print axioms lowerForAll
#print axioms certaintyMix
#print axioms uncertaintyAversion
#print axioms model
#print axioms ambiguityExample
end LeanMathProofs.Range1051_1100.N1068
