import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
/- Axioms 15(6), 389 (2026), DOI 10.3390/axioms15060389,
   Theorems 1 and 2; source defining equation (10). -/
namespace LeanMathProofs.Range0551_0600.N0554
open Set
private theorem cubic_strict : StrictMonoOn (fun y : ℝ=>y-y^3/3) (Icc 0 1) := by
  intro a ha b hb h
  have h1 : a^2<1 := by nlinarith [ha.1,ha.2,h,hb.2]
  have h2 : b^2≤1 := by nlinarith [hb.1,hb.2]
  have h3 : a*b≤1 := by nlinarith [sq_nonneg (a-b)]
  have H := mul_pos (sub_pos.mpr h) (show 0<3-a^2-a*b-b^2 by linarith)
  change a-a^3/3<b-b^3/3
  nlinarith
theorem root_exists (x : ℝ) (hx : x∈Ioo 0 (2/3)) :
    ∃! y : ℝ, y∈Ioo 0 1 ∧ x=y-y^3/3 := by
  have H := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num)
      (f := fun y : ℝ=>y-y^3/3) (by fun_prop)
  have hx' : x∈Icc ((fun y : ℝ=>y-y^3/3) 0) ((fun y : ℝ=>y-y^3/3) 1) := by norm_num; exact ⟨hx.1.le,hx.2.le⟩
  obtain ⟨y,hy,he⟩ := H hx'
  have hy' : y∈Ioo 0 1 := by
    constructor
    · by_contra! h; have h0 : y=0 := le_antisymm h hy.1; subst y; norm_num at he; linarith [hx.1]
    · by_contra! h; have h0 : y=1 := le_antisymm hy.2 h; subst y; norm_num at he; linarith [hx.2]
  refine ⟨y,⟨hy',he.symm⟩,?_⟩
  intro z hz
  exact cubic_strict.injOn ⟨hz.1.1.le,hz.1.2.le⟩ hy (hz.2.symm.trans he.symm)
theorem solution {x y : ℝ} (hy : 0<y) (hy1 : y<1) (hx : x=y-y^3/3) :
    3<2*y/x+(y/(1+y^2))/x ∧ 2<(y/x)^2+(y/(1+y^2))/x := by
  have hy2 : y^2<1 := by nlinarith
  have hxpos : 0<x := by rw [hx,show y-y^3/3=y*(1-y^2/3) by ring]; exact mul_pos hy (by linarith)
  have hd : 0<1+y^2 := by positivity
  have H : 0<y^5 := by positivity
  have hH : 0<2*y+y/(1+y^2)-3*x := by
    have hEq : 2*y+y/(1+y^2)-3*x=y^5/(1+y^2) := by rw [hx]; field_simp; ring
    rw [hEq]; positivity
  have hfirst : 3<2*y/x+(y/(1+y^2))/x := by
    rw [← add_div]
    apply (lt_div_iff₀ hxpos).mpr
    linarith
  have hh : 1<y/x := (lt_div_iff₀ hxpos).mpr (by rw [hx]; nlinarith [show 0<y^3 by positivity])
  have hF : 3<2*(y/x)+(y/(1+y^2))/x := by convert hfirst using 1; ring
  exact ⟨hfirst,by nlinarith [sq_nonneg (y/x-1),hF]⟩
#print axioms root_exists
#print axioms solution
end LeanMathProofs.Range0551_0600.N0554
