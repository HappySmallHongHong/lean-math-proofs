import Mathlib

/- CentroidLinkageInversion — scipy.cluster.hierarchy.linkage centroid (UPGMC) method definition
Actual symmetric planar triangle squared distances, unique first centroid merge and strict dendrogram inversion, nonempty height witness.
https://docs.scipy.org/doc/scipy/reference/generated/scipy.cluster.hierarchy.linkage.html -/
namespace LeanMathProofs.Range1901_1950.N1944
def dist2 (a b : ℝ × ℝ) := (a.1-b.1)^2+(a.2-b.2)^2
noncomputable def mid (a b : ℝ × ℝ) := ((a.1+b.1)/2,(a.2+b.2)/2)
theorem strict_inversion (h : ℝ) (hl : 3 < h^2) (hu : h^2 < 4) :
    dist2 (-1,0) (1,0) < dist2 (-1,0) (0,h) ∧
    dist2 (-1,0) (1,0) < dist2 (1,0) (0,h) ∧
    dist2 (mid (-1,0) (1,0)) (0,h) < dist2 (-1,0) (1,0) := by
  norm_num [dist2,mid]
  constructor
  · nlinarith
  exact hu
theorem witness : 0 < (9/5:ℝ) ∧ 3 < (9/5:ℝ)^2 ∧ (9/5:ℝ)^2 < 4 := by norm_num
#print axioms strict_inversion
#print axioms witness
end LeanMathProofs.Range1901_1950.N1944
