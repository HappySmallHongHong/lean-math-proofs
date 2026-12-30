import Mathlib

/- CalinskiHarabaszPartition — scikit-learn clustering 2.3 Calinski-Harabasz math formulation
Two pairs of four ordered real points: actual mean-based within/between dispersion, total decomposition and strict CH ratio preference over crossing partition.
https://scikit-learn.org/stable/modules/clustering.html -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1801_1850.N1809
def mean (a b : ℝ) := (a+b)/2
def grand (a b c d : ℝ) := (a+b+c+d)/4
def within (a b c d : ℝ) := (a-mean a b)^2+(b-mean a b)^2+(c-mean c d)^2+(d-mean c d)^2
def between (a b c d : ℝ) := 2*(mean a b-grand a b c d)^2+2*(mean c d-grand a b c d)^2
def total (a b c d : ℝ) := (a-grand a b c d)^2+(b-grand a b c d)^2+(c-grand a b c d)^2+(d-grand a b c d)^2
def ch (a b c d : ℝ) := 2*between a b c d/within a b c d
theorem decomposition (a b c d : ℝ) : total a b c d = within a b c d + between a b c d := by
 unfold total within between mean grand; ring
theorem contiguous_preferred (a g b : ℝ) (ha : 0<a) (hg : 0<g) (hb : 0<b) :
 ch 0 a (a+g) (a+g+b) > ch 0 (a+g) a (a+g+b) := by
 have h1 : 0<within 0 a (a+g) (a+g+b) := by
   unfold within mean; nlinarith [sq_pos_of_pos ha,sq_nonneg b]
 have h2 : 0<within 0 (a+g) a (a+g+b) := by
   unfold within mean; nlinarith [sq_pos_of_pos (add_pos ha hg),sq_nonneg (g+b)]
 have h3 : within 0 a (a+g) (a+g+b) < within 0 (a+g) a (a+g+b) := by
   unfold within mean; nlinarith [mul_pos ha hg,mul_pos hg hb,sq_pos_of_pos hg]
 have ht : total 0 a (a+g) (a+g+b) = total 0 (a+g) a (a+g+b) := by unfold total grand; ring
 have htpos : 0<total 0 a (a+g) (a+g+b) := by
   rw [decomposition]
   have hb' : 0 ≤ between 0 a (a+g) (a+g+b) := by unfold between; positivity
   linarith
 have hmain := mul_pos htpos (sub_pos.mpr h3)
 unfold ch
 apply (div_lt_div_iff₀ h2 h1).2
 have hB1 : between 0 a (a+g) (a+g+b) = total 0 a (a+g) (a+g+b)-within 0 a (a+g) (a+g+b) := by linarith [decomposition 0 a (a+g) (a+g+b)]
 have hB2 : between 0 (a+g) a (a+g+b) = total 0 a (a+g) (a+g+b)-within 0 (a+g) a (a+g+b) := by linarith [decomposition 0 (a+g) a (a+g+b)]
 rw [hB1,hB2]; nlinarith
theorem actual_example : ch 0 1 3 4 > ch 0 3 1 4 := by norm_num [ch,within,between,mean,grand]
#print axioms decomposition
#print axioms contiguous_preferred
#print axioms actual_example
end LeanMathProofs.Range1801_1850.N1809
