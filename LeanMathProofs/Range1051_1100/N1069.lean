import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! Goodman and Kruskal, Measures of Association for Cross Classifications (1954),
DOI10.1080/01621459.1954.10501231, directional proportional prediction-error
reduction, two-by-two population table. -/
noncomputable section
namespace LeanMathProofs.Range1051_1100.N1069
structure Table where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ha : 0≤a
  hb : 0≤b
  hc : 0≤c
  hd : 0≤d
def error0 (T : Table) := min (T.a+T.c) (T.b+T.d)
def error1 (T : Table) := min T.a T.b+min T.c T.d
def lambda (T : Table) := (error0 T-error1 T)/error0 T

theorem predictionImproves (T : Table) : 0≤error1 T ∧ error1 T≤error0 T := by
  unfold error0 error1
  constructor
  · exact add_nonneg (le_min T.ha T.hb) (le_min T.hc T.hd)
  · apply le_min
    · exact add_le_add (min_le_left _ _) (min_le_left _ _)
    · exact add_le_add (min_le_right _ _) (min_le_right _ _)

theorem bounded (T : Table) (h : 0<error0 T) : 0≤lambda T ∧ lambda T≤1 := by
  obtain ⟨h1,h2⟩ := predictionImproves T
  unfold lambda
  exact ⟨div_nonneg (sub_nonneg.mpr h2) h.le,(div_le_one h).2 (by linarith)⟩

def model : Table := ⟨3,1,0,2,by norm_num,by norm_num,by norm_num,by norm_num⟩
def swap : Table := ⟨3,0,1,2,by norm_num,by norm_num,by norm_num,by norm_num⟩
theorem asymmetric : lambda model=2/3 ∧ lambda swap=1/2 := by
  norm_num [lambda,error0,error1,model,swap,min_def]
#print axioms predictionImproves
#print axioms bounded
#print axioms model
#print axioms asymmetric
end LeanMathProofs.Range1051_1100.N1069
