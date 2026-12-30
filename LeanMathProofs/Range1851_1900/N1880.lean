import Mathlib

/- LuitenHOTATrackFragmentation — Luiten et al original arXiv2009.07736 Eqs10–13 and DetA/AssA decomposition
Purely abstract finite already-matched label fragmentation: count-based association score exact squared HOTA with perfect detection, sharp bound and label witness. No real surveillance, targeting, motion or tracking applications.
https://arxiv.org/pdf/2009.07736 -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1851_1900.N1880
-- Toy finite abstract labels; every detection is already matched, no operational tracking.
def ass (m n : ℝ) := (m*(m/(m+n))+n*(n/(m+n)))/(m+n)
theorem association_formula (m n : ℝ) (hm : 0 < m) (hn : 0 < n) : ass m n=(m^2+n^2)/(m+n)^2 := by
 have hd : m+n ≠ 0 := ne_of_gt (by positivity)
 unfold ass; field_simp [hd]; ring
theorem strict_upper_and_sharp_lower (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
 1/2 ≤ ass m n ∧ ass m n < 1 ∧ (ass m n = 1/2 ↔ m=n) := by
 rw [association_formula m n hm hn]
 have hd : 0 < (m+n)^2 := by positivity
 constructor
 · rw [le_div_iff₀ hd]; nlinarith [sq_nonneg (m-n)]
 constructor
 · rw [div_lt_iff₀ hd]; nlinarith [mul_pos hm hn]
 · rw [div_eq_iff (ne_of_gt hd)]
   constructor
   · intro hh
     have hz : (m-n)^2=0 := by nlinarith
     nlinarith
   · rintro rfl; ring
def labels (m n : ℕ) := List.replicate m false++List.replicate n true
theorem actual_counts (m n : ℕ) : (labels m n).length=m+n ∧ (labels m n).count false=m ∧ (labels m n).count true=n := by
 simp [labels,List.count_replicate]
theorem actual_fragment : ass 2 2=1/2 ∧ ass 3 1=5/8 ∧ ass 4 0=1 := by norm_num [ass]
def detection (tp fp fn : ℝ) := tp/(tp+fp+fn)
def hotaSquared (m n : ℝ) := detection (m+n) 0 0*ass m n
theorem actual_squared_metric (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
 hotaSquared m n=(m^2+n^2)/(m+n)^2 := by
 have hd : m+n≠0 := ne_of_gt (by positivity)
 simp [hotaSquared,detection,hd,association_formula m n hm hn]
#print axioms actual_squared_metric
#print axioms association_formula
#print axioms strict_upper_and_sharp_lower
#print axioms actual_counts
#print axioms actual_fragment
end LeanMathProofs.Range1851_1900.N1880
