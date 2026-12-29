import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Krippendorff, *Computing Krippendorff's Alpha-Reliability* (2011),
pp.1–3 and 7–8: pairable coincidence matrix, nominal disagreement,
and expected coincidence without replacement. Two categories; matrix
[[a,b],[b,c]], with positive margins and more than one pairable value.
For two complete raters the pooled-marginal with-replacement coefficient
is Scott's pi. Real nonnegative entries also allow fractional weighted
coincidences in the general multi-rater construction. -/
namespace LeanMathProofs.Range1201_1250.N1203
noncomputable section
structure Coincidence where
  a : ℝ
  b : ℝ
  c : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  h0 : 0 < a+b
  h1 : 0 < b+c
  hn : 1 < (a+b)+(b+c)

def n (m : Coincidence) := (m.a+m.b)+(m.b+m.c)
def m0 (m : Coincidence) := m.a+m.b
def m1 (m : Coincidence) := m.b+m.c
def observed (m : Coincidence) := 2*m.b/n m
def expected (m : Coincidence) := 2*m0 m*m1 m/(n m*(n m-1))
def expectedWithReplacement (m : Coincidence) := 2*m0 m*m1 m/(n m)^2
def alpha (m : Coincidence) := 1-observed m/expected m
def pooledPi (m : Coincidence) := 1-observed m/expectedWithReplacement m

theorem reduced (m : Coincidence) :
    alpha m = 1-m.b*(n m-1)/(m0 m*m1 m) := by
  have hn : n m ≠ 0 := ne_of_gt (by linarith [m.hn, show n m = (m.a+m.b)+(m.b+m.c) from rfl])
  have hn1 : n m-1 ≠ 0 := ne_of_gt (sub_pos.mpr m.hn)
  have h0 : m0 m ≠ 0 := ne_of_gt m.h0
  have h1 : m1 m ≠ 0 := ne_of_gt m.h1
  unfold alpha observed expected
  field_simp [hn,hn1,h0,h1]
  ring

theorem finite_population_correction (m : Coincidence) :
    alpha m = 1 - (1-pooledPi m)*(n m-1)/n m := by
  rw [reduced]
  have hn : n m ≠ 0 := ne_of_gt (by linarith [m.hn, show n m = (m.a+m.b)+(m.b+m.c) from rfl])
  have h0 : m0 m ≠ 0 := ne_of_gt m.h0
  have h1 : m1 m ≠ 0 := ne_of_gt m.h1
  unfold pooledPi observed expectedWithReplacement
  field_simp [hn,h0,h1]
  ring

theorem alpha_upper_one (m : Coincidence) : alpha m ≤ 1 := by
  rw [reduced]
  have hd : 0 ≤ m.b*(n m-1)/(m0 m*m1 m) :=
    div_nonneg (mul_nonneg m.hb (sub_nonneg.mpr (le_of_lt m.hn)))
      (mul_nonneg m.h0.le m.h1.le)
  linarith

theorem alpha_lower_sharp (m : Coincidence) : -1+2/n m ≤ alpha m := by
  rw [reduced]
  have hn : 0 < n m := by unfold n; linarith [m.hn]
  have hd : 0 < m0 m*m1 m := mul_pos m.h0 m.h1
  have hb0 : m.b ≤ m0 m := by unfold m0; linarith [m.ha]
  have hb1 : m.b ≤ m1 m := by unfold m1; linarith [m.hc]
  have hb : m.b*n m ≤ 2*m0 m*m1 m := by
    have he : n m = m0 m+m1 m := rfl
    rcases le_total (m0 m) (m1 m) with h|h
    · have hA := mul_nonneg (sub_nonneg.mpr hb0) hn.le
      have hB := mul_nonneg m.h0.le (sub_nonneg.mpr h)
      nlinarith
    · have hA := mul_nonneg (sub_nonneg.mpr hb1) hn.le
      have hB := mul_nonneg m.h1.le (sub_nonneg.mpr h)
      nlinarith
  have hm := mul_nonneg (show 0 ≤ n m-1 from sub_nonneg.mpr (le_of_lt m.hn))
    (sub_nonneg.mpr hb)
  apply (le_sub_comm).mpr
  apply (div_le_iff₀ hd).mpr
  have hr : 1 - (-1 + 2 / n m) = 2*(n m-1)/n m := by
    field_simp [ne_of_gt hn]
    ring
  rw [hr, div_mul_eq_mul_div]
  apply (le_div_iff₀ hn).mpr
  nlinarith

def oppositePairs : Coincidence :=
  ⟨0,2,0,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
theorem sharp_model :
    alpha oppositePairs = -1/2 ∧ pooledPi oppositePairs = -1 ∧
    alpha oppositePairs = -1+2/n oppositePairs := by
  norm_num [alpha,pooledPi,observed,expected,expectedWithReplacement,n,m0,m1,oppositePairs]

-- Published binary worked example, p.2–3: margins 14 and 6, 20 values.
def sourceExample : Coincidence :=
  ⟨10,4,2,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
theorem source_example_exact : alpha sourceExample = 2/21 := by
  norm_num [alpha,observed,expected,n,m0,m1,sourceExample]

#print axioms source_example_exact
#print axioms reduced
#print axioms finite_population_correction
#print axioms alpha_upper_one
#print axioms alpha_lower_sharp
#print axioms sharp_model
end
end LeanMathProofs.Range1201_1250.N1203
