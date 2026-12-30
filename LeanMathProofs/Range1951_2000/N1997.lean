import Mathlib
/- HjorthVarianceDynamics — AntroPy hjorth_params Notes definitions (unit-sample population variances)
Actual four scalar values and derived first/second differences; squared mobility and complexity formulas, positive-variance affine scale and translation invariance, order contrast on two equal multisets. No clinical or physiological inference.
https://raphaelvallat.com/antropy/generated/antropy.hjorth_params.html -/
namespace LeanMathProofs.Range1951_2000.N1997
def v2 (a b : ℚ) := (a-b)^2/4
def v3 (a b c : ℚ) := ((a-b)^2+(a-c)^2+(b-c)^2)/9
def v4 (a b c d : ℚ) := ((a-b)^2+(a-c)^2+(a-d)^2+(b-c)^2+(b-d)^2+(c-d)^2)/16
def mobilitySq (a b c d : ℚ) := v3 (b-a) (c-b) (d-c)/v4 a b c d
def complexitySq (a b c d : ℚ) := v2 (c-2*b+a) (d-2*c+b)*v4 a b c d/(v3 (b-a) (c-b) (d-c))^2
theorem population_moments (a b c d : ℚ) :
    v4 a b c d=((a-(a+b+c+d)/4)^2+(b-(a+b+c+d)/4)^2+(c-(a+b+c+d)/4)^2+(d-(a+b+c+d)/4)^2)/4 ∧
    v3 a b c=((a-(a+b+c)/3)^2+(b-(a+b+c)/3)^2+(c-(a+b+c)/3)^2)/3 := by
  unfold v4 v3
  constructor <;> ring
theorem scaled_moments (a b c d k t : ℚ) :
    v4 (k*a+t) (k*b+t) (k*c+t) (k*d+t)=k^2*v4 a b c d ∧
    v3 (k*b+t-(k*a+t)) (k*c+t-(k*b+t)) (k*d+t-(k*c+t))=k^2*v3 (b-a) (c-b) (d-c) ∧
    v2 (k*c+t-2*(k*b+t)+(k*a+t)) (k*d+t-2*(k*c+t)+(k*b+t))=k^2*v2 (c-2*b+a) (d-2*c+b) := by
  unfold v2 v3 v4
  constructor
  · ring
  constructor <;> ring
theorem affine_invariance (a b c d k t : ℚ) (hk:k≠0)
    (h4:v4 a b c d≠0) (h3:v3 (b-a) (c-b) (d-c)≠0) :
    mobilitySq (k*a+t) (k*b+t) (k*c+t) (k*d+t)=mobilitySq a b c d ∧
    complexitySq (k*a+t) (k*b+t) (k*c+t) (k*d+t)=complexitySq a b c d := by
  rcases scaled_moments a b c d k t with ⟨x,y,z⟩
  unfold mobilitySq complexitySq
  rw [x,y,z]
  constructor <;> field_simp <;> ring
theorem actual_order_contrast :
    v4 0 1 0 1=v4 0 0 1 1 ∧ v4 0 1 0 1=1/4 ∧
    mobilitySq 0 1 0 1=32/9 ∧ mobilitySq 0 0 1 1=8/9 ∧
    complexitySq 0 1 0 1=81/64 ∧ complexitySq 0 0 1 1=81/16 := by
  norm_num [v2,v3,v4,mobilitySq,complexitySq]
#print axioms population_moments
#print axioms scaled_moments
#print axioms affine_invariance
#print axioms actual_order_contrast
end LeanMathProofs.Range1951_2000.N1997
