import Mathlib

/- MardiaMahalanobisTwo — Sumikawa Koizumi Seo technical report TR13-03, §2, Eq(2.4),(2.5), explicit invariance claim; Mardia 1970 original DOI
Exact 2×2 inverse-covariance pair Gram product invariant under arbitrary shear, both finite statistics invariant; actual centered ±e1,±e2 covariance diagonal half, transformed off-diagonal nonzero. No Gaussian sampling theorem. Raw report explicitly states source formula, not original Mardia PDF.
https://www.math.sci.hiroshima-u.ac.jp/stat/TR/TR13/TR13-03.pdf -/

namespace LeanMathProofs.Range1701_1750.N1750
noncomputable section
-- Mardia skewness/kurtosis uses Gram products of centered observations
-- with inverse covariance. Explicit two-dimensional non-diagonal transformation.
def gram (u v w x y z t : ℝ) := (w*x*z-v*(x*t+y*z)+u*y*t)/(u*w-v^2)
def shearGram (u v w h x y z t : ℝ) :=
  gram (u+2*h*v+h^2*w) (v+h*w) w (x+h*y) y (z+h*t) t
theorem shear_invariance (u v w h x y z t : ℝ) (hd : u*w-v^2 ≠ 0) :
 shearGram u v w h x y z t = gram u v w x y z t := by
  unfold shearGram gram
  have he : (u+2*h*v+h^2*w)*w-(v+h*w)^2=u*w-v^2 := by ring
  rw [he]
  field_simp [hd]
  ring
def skew {ι : Type*} (s : Finset ι) (u v w : ℝ) (x y : ι → ℝ) :=
 (∑ i ∈ s,∑ j ∈ s, (gram u v w (x i) (y i) (x j) (y j))^3)/(s.card:ℝ)^2
def kurt {ι : Type*} (s : Finset ι) (u v w : ℝ) (x y : ι → ℝ) :=
 (∑ i ∈ s,(gram u v w (x i) (y i) (x i) (y i))^2)/(s.card:ℝ)
theorem both_statistics_shear {ι : Type*} (s : Finset ι) (u v w h : ℝ) (x y : ι → ℝ)
 (hd : u*w-v^2 ≠ 0) :
  skew s (u+2*h*v+h^2*w) (v+h*w) w (fun i=>x i+h*y i) y=skew s u v w x y ∧
  kurt s (u+2*h*v+h^2*w) (v+h*w) w (fun i=>x i+h*y i) y=kurt s u v w x y := by
  unfold skew kurt
  constructor <;> congr 1
  · apply Finset.sum_congr rfl; intro i hi
    apply Finset.sum_congr rfl; intro j hj
    exact congrArg (fun a:ℝ=>a^3) (shear_invariance u v w h (x i) (y i) (x j) (y j) hd)
  · apply Finset.sum_congr rfl; intro i hi
    exact congrArg (fun a:ℝ=>a^2) (shear_invariance u v w h (x i) (y i) (x i) (y i) hd)
-- Centered four points ±e1, ±e2 imply covariance diag(1/2,1/2).
theorem witness_shear : shearGram (1/2) 0 (1/2) 2 0 1 0 1=2 ∧
 (1/2+2*2*0+2^2*(1/2):ℝ)*(1/2)-(0+2*(1/2))^2=1/4 := by norm_num [shearGram,gram]
#print axioms shear_invariance
#print axioms both_statistics_shear
#print axioms witness_shear
end
end LeanMathProofs.Range1701_1750.N1750
