import Mathlib.Tactic
/-! Geary (1954), contiguity ratio, path with three vertices and
symmetric adjacency weights. Consecutive differences u,v.
C=3/4*(u²+v²)/(u²+uv+v²), nonconstant data. -/
namespace LeanMathProofs.Range1351_1400.N1366
noncomputable def mean (a b c : ℝ) := (a+b+c)/3
noncomputable def centeredSS (a b c : ℝ) :=
  (a-mean a b c)^2+(b-mean a b c)^2+(c-mean a b c)^2
noncomputable def geary (a b c : ℝ) := ((a-b)^2+(b-c)^2)/(2*centeredSS a b c)
noncomputable def reduced (u v : ℝ) := 3*(u^2+v^2)/(4*(u^2+u*v+v^2))

theorem ss_identity (a b c : ℝ) :
    centeredSS a b c=(2/3)*((a-b)^2+(a-b)*(b-c)+(b-c)^2) := by
  unfold centeredSS mean
  ring

theorem reduction {a b c : ℝ} (h : centeredSS a b c>0) :
    geary a b c=reduced (a-b) (b-c) := by
  have he := ss_identity a b c
  have hp : 0<(a-b)^2+(a-b)*(b-c)+(b-c)^2 := by linarith
  unfold geary reduced
  rw [he]
  field_simp
  ring

theorem strict_domain {u v : ℝ} (h : u≠0 ∨ v≠0) : 0<u^2+u*v+v^2 := by
  rcases h with h|h
  · nlinarith [sq_pos_of_ne_zero h,sq_nonneg (u+2*v)]
  · nlinarith [sq_pos_of_ne_zero h,sq_nonneg (2*u+v)]

theorem sharp_bounds {u v : ℝ} (h : u≠0 ∨ v≠0) :
    1/2≤reduced u v ∧ reduced u v≤3/2 := by
  have hp := strict_domain h
  have hq : 0<4*(u^2+u*v+v^2) := by positivity
  unfold reduced
  constructor
  · apply (le_div_iff₀ hq).2
    nlinarith [sq_nonneg (u-v)]
  · apply (div_le_iff₀ hq).2
    nlinarith [sq_nonneg (u+v)]

theorem path_witness : geary 2 1 0=1/2 ∧ geary 1 0 1=3/2 := by
  norm_num [geary,centeredSS,mean]
#print axioms ss_identity
#print axioms reduction
#print axioms strict_domain
#print axioms sharp_bounds
#print axioms path_witness
end LeanMathProofs.Range1351_1400.N1366
