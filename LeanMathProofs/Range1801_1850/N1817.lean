import Mathlib

/- JaroWinklerTriangle — NLTK source jaro_similarity and jaro_winkler_similarity variant no threshold
NLTK Jaro-Winkler variant with zero match window (max length two), no transpositions in aligned fixtures; actual Boolean strings representing a/aa/ba prove triangle violation and prefix boost bound.
https://raw.githubusercontent.com/nltk/nltk/develop/nltk/metrics/distance.py -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1801_1850.N1817
-- At max length 2, the source window is zero: compare aligned positions only.
def matchCount (a b : List Bool) : ℕ := ((a.zip b).filter (fun p => p.1 == p.2)).length
def prefixCount (a b : List Bool) : ℕ := ((a.zip b).takeWhile (fun p => p.1 == p.2)).length
def jaro (a b : List Bool) : ℝ := if a=b then 1 else
 if matchCount a b=0 then 0 else ((matchCount a b:ℝ)/a.length+(matchCount a b:ℝ)/b.length+1)/3
def jw (a b : List Bool) : ℝ := jaro a b+(prefixCount a b:ℝ)/10*(1-jaro a b)
theorem boost_identity (s l p : ℝ) : 1-(s+l*p*(1-s))=(1-l*p)*(1-s) := by ring
theorem boost_bounds (s l p : ℝ) (hs1 : s≤1) (h : 0≤l*p) (h1 : l*p≤1) :
 s≤s+l*p*(1-s) ∧ s+l*p*(1-s)≤1 := by
 have h2 := mul_nonneg h (sub_nonneg.mpr hs1)
 have h3 := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hs1)
 constructor <;> nlinarith
theorem actual_zero_window : matchCount [false] [false,false]=1 ∧ matchCount [false] [true,false]=0 ∧
 matchCount [false,false] [true,false]=1 ∧ prefixCount [false] [false,false]=1 ∧ prefixCount [false,false] [true,false]=0 := by decide
theorem actual_scores : jw [false] [true,false]=0 ∧ jw [false] [false,false]=17/20 ∧
 jw [false,false] [true,false]=2/3 := by norm_num [jw,jaro,matchCount,prefixCount,List.zip]
theorem triangle_fails : 1-jw [false] [true,false] > (1-jw [false] [false,false])+(1-jw [false,false] [true,false]) := by
 rw [actual_scores.1,actual_scores.2.1,actual_scores.2.2]; norm_num
#print axioms boost_identity
#print axioms boost_bounds
#print axioms actual_zero_window
#print axioms actual_scores
#print axioms triangle_fails
end LeanMathProofs.Range1801_1850.N1817
