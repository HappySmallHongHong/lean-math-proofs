import Mathlib.Tactic
/-! Neyman, On the Two Different Aspects of the Representative Method,
JRSS 97 (1934), 558–625. Continuous two-stratum allocation with fixed
total sample size and equal per-unit costs. Positive stratum weights
a=N₁S₁,b=N₂S₂; minimize a²/x+b²/y (constant finite-population term omitted). -/
namespace LeanMathProofs.Range1251_1300.N1258
noncomputable def objective (a b x y : ℝ) := a^2/x+b^2/y

theorem gap_formula {a b x y : ℝ} (hx : 0<x) (hy : 0<y) :
    objective a b x y-(a+b)^2/(x+y) =
      (a*y-b*x)^2/(x*y*(x+y)) := by
  unfold objective
  have h : x+y≠0 := by positivity
  field_simp
  ring

theorem optimum_criterion {a b x y : ℝ} (hx : 0<x) (hy : 0<y) :
    (a+b)^2/(x+y)≤objective a b x y ∧
    (objective a b x y=(a+b)^2/(x+y) ↔ a*y=b*x) := by
  have hd : 0<x*y*(x+y) := by positivity
  have h := gap_formula (a:=a) (b:=b) hx hy
  have hnon : 0≤(a*y-b*x)^2/(x*y*(x+y)) := by positivity
  constructor
  · linarith
  · constructor
    · intro he
      have hz : (a*y-b*x)^2/(x*y*(x+y))=0 := by linarith
      rcases div_eq_zero_iff.mp hz with hh|hh
      · nlinarith
      · exact False.elim (hd.ne' hh)
    · intro he; rw [he,sub_self,zero_pow (by decide : (2:ℕ)≠0),zero_div] at h; linarith

theorem allocation_realizes {a b n : ℝ} (ha : 0<a) (hb : 0<b) (hn : 0<n) :
    let x:=n*a/(a+b)
    let y:=n*b/(a+b)
    0<x ∧ 0<y ∧ x+y=n ∧ objective a b x y=(a+b)^2/n := by
  dsimp
  have hx : 0<n*a/(a+b) := by positivity
  have hy : 0<n*b/(a+b) := by positivity
  have hsum : n*a/(a+b)+n*b/(a+b)=n := by
    field_simp; ring
  refine ⟨hx,hy,hsum,?_⟩
  have hcross : a*(n*b/(a+b))=b*(n*a/(a+b)) := by ring
  have he := (optimum_criterion hx hy).2.mpr hcross
  rwa [hsum] at he

theorem nontrivial_model : objective 2 1 4 2=3/2 := by norm_num [objective]
#print axioms gap_formula
#print axioms optimum_criterion
#print axioms allocation_realizes
#print axioms nontrivial_model
end LeanMathProofs.Range1251_1300.N1258
