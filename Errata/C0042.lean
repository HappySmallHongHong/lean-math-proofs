import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
/- DOI 10.3390/axioms15060389, Section 6, Theorems 6–7.
   Source para-hyperbolic angle p(y)=y-y³/3; tangent value q(y)=y/(1+y²).
   Correct inverse-domain restriction and corrected inequalities. -/
namespace LeanMathProofs.Corrections.C0042
open Set
noncomputable def p (y : ℝ) := y - y^3/3
noncomputable def q (y : ℝ) := y/(1+y^2)
noncomputable def shafer (x : ℝ) := 3*x/(1+2*Real.sqrt (1+x^2))

theorem q_le_half (y : ℝ) : q y ≤ 1/2 := by
  unfold q
  apply (div_le_iff₀ (by positivity : 0 < 1+y^2)).mpr
  nlinarith [sq_nonneg (y-1)]

theorem range_counterexample : (0:ℝ)<3/5 ∧ (3/5:ℝ)<2/3 ∧
    ¬ ∃ y : ℝ, y ∈ Icc (0:ℝ) 1 ∧ q y = 3/5 := by
  refine ⟨by norm_num,by norm_num,?_⟩
  rintro ⟨y,_,h⟩
  linarith [q_le_half y]

theorem p_strict : StrictMonoOn p (Icc (0:ℝ) 1) := by
  intro a ha b hb hab
  have ha2 : a^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr (hab.trans_le hb.2)) (show 0<a+1 by linarith [ha.1])]
  have hb2 : b^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) (show 0≤b+1 by linarith [hb.1])]
  have hab2 : a*b ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right ha.2 hb.1]
  have hpos : 0 < 1-(a^2+a*b+b^2)/3 := by linarith
  have e : p b - p a = (b-a)*(1-(a^2+a*b+b^2)/3) := by unfold p; ring
  linarith [mul_pos (sub_pos.mpr hab) hpos]

theorem q_strict : StrictMonoOn q (Icc (0:ℝ) 1) := by
  intro a ha b hb hab
  have ha1 : a < 1 := hab.trans_le hb.2
  have hab1 : a*b < 1 := by
    have h := mul_le_mul_of_nonneg_left hb.2 ha.1
    linarith
  unfold q
  apply (div_lt_div_iff₀ (by positivity : 0<1+a^2) (by positivity : 0<1+b^2)).mpr
  nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hab1)]

theorem q_range (x : ℝ) : (∃ y ∈ Icc (0:ℝ) 1, q y=x) ↔ x ∈ Icc (0:ℝ) (1/2) := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨div_nonneg hy.1 (by positivity),q_le_half y⟩
  · intro hx
    have hc : Continuous q := by
      unfold q
      exact continuous_id.div (continuous_const.add (continuous_id.pow 2)) (fun x => by positivity)
    have h := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) hc.continuousOn
    have hh : x∈Icc (q 0) (q 1) := by
      rw [show q 0=0 by norm_num [q],show q 1=1/2 by norm_num [q]]
      exact hx
    exact h hh

theorem p_exists (x : ℝ) (hx : x∈Icc (0:ℝ) (2/3)) :
    ∃ y ∈ Icc (0:ℝ) 1, p y=x := by
  have hc : Continuous p := by unfold p; fun_prop
  have h := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) hc.continuousOn
  have hh : x∈Icc (p 0) (p 1) := by
    rw [show p 0=0 by norm_num [p],show p 1=2/3 by norm_num [p]]
    exact hx
  exact h hh

theorem forward_bounds (y : ℝ) (hy0 : 0<y) (hy1 : y<1) :
    q y < p y ∧ p y/(1+(p y)^2) < q y ∧ q y < shafer (p y) ∧ shafer (p y) < p y := by
  have hy2 : 0<y^2 := by positivity
  have hy2b : y^2<1 := by nlinarith [mul_pos (sub_pos.mpr hy1) (show 0<y+1 by linarith)]
  have hy3 : 0<y^3 := by positivity
  have hp0 : 0<p y := by
    unfold p
    nlinarith [mul_pos hy0 (show 0<3-y^2 by linarith)]
  have hpy : p y<y := by unfold p; linarith
  have hp1 : p y<1 := hpy.trans hy1
  have hq0 : 0<q y := div_pos hy0 (by positivity)
  have hqp : q y < p y := by
    unfold q p
    apply (div_lt_iff₀ (by positivity : 0<1+y^2)).mpr
    nlinarith [mul_pos hy3 (show 0<2-y^2 by linarith)]
  have hlow : p y/(1+(p y)^2) < q y := by
    change q (p y) < q y
    exact q_strict ⟨hp0.le,hp1.le⟩ ⟨hy0.le,hy1.le⟩ hpy
  have hs0 : 0≤Real.sqrt (1+(p y)^2) := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt (1+(p y)^2))^2 = 1+(p y)^2 := Real.sq_sqrt (by positivity)
  have hs1 : 1 < Real.sqrt (1+(p y)^2) := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤1+Real.sqrt (1+(p y)^2) by linarith),sq_pos_of_pos hp0]
  have hx2 : (p y)^2 < y^2 := by nlinarith [mul_pos (sub_pos.mpr hpy) (show 0<y+p y by linarith)]
  have hsq : Real.sqrt (1+(p y)^2) ≤ 1+(p y)^2/2 := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0<Real.sqrt (1+(p y)^2)+(1+(p y)^2/2) by positivity),sq_nonneg ((p y)^2/2)]
  have hsupper : 2*Real.sqrt (1+(p y)^2) < 2+2*y^2-y^4 := by
    nlinarith [mul_pos hy2 (show 0<1-y^2 by linarith)]
  have hsh : q y < shafer (p y) := by
    unfold q shafer
    apply (div_lt_div_iff₀ (by positivity : 0<1+y^2) (by positivity : 0<1+2*Real.sqrt (1+(p y)^2))).mpr
    have hh := mul_pos hy0 (show 0<2+2*y^2-y^4-2*Real.sqrt (1+(p y)^2) by linarith)
    unfold p at *
    nlinarith
  have hshx : shafer (p y) < p y := by
    unfold shafer
    apply (div_lt_iff₀ (by positivity : 0<1+2*Real.sqrt (1+(p y)^2))).mpr
    nlinarith [mul_pos hp0 (show 0<2*Real.sqrt (1+(p y)^2)-2 by linarith)]
  exact ⟨hqp,hlow,hsh,hshx⟩

/-- Both corrected chains hold on the exact positive inverse domain.
    The forward angle is parametrized by y and its inverse tangent by z. -/
theorem corrected (x : ℝ) (hx0 : 0<x) (hx1 : x≤1/2) :
    ∃ y z : ℝ, y∈Ioo (0:ℝ) 1 ∧ z∈Ioc (0:ℝ) 1 ∧
      p y=x ∧ q z=x ∧
      x/(1+x^2) < q y ∧ q y < p z ∧ q y < shafer x ∧ shafer x < p z := by
  obtain ⟨y,hy,hey⟩ := p_exists x ⟨hx0.le,by linarith⟩
  obtain ⟨z,hz,hez⟩ := (q_range x).mpr ⟨hx0.le,hx1⟩
  have hy0 : 0<y := by
    by_contra! h
    have : y=0 := le_antisymm h hy.1
    rw [this] at hey; simp [p] at hey; linarith
  have hy1 : y<1 := by
    by_contra! h
    have : y=1 := le_antisymm hy.2 h
    rw [this] at hey; norm_num [p] at hey; linarith
  have hz0 : 0<z := by
    by_contra! h
    have : z=0 := le_antisymm h hz.1
    rw [this] at hez; simp [q] at hez; linarith
  have H := forward_bounds y hy0 hy1
  have HZ : x < p z := by
    rcases lt_or_eq_of_le hz.2 with hz1|hz1
    · rw [← hez]; exact (forward_bounds z hz0 hz1).1
    · rw [hz1]; norm_num [p]; linarith
  rw [hey] at H
  exact ⟨y,z,⟨hy0,hy1⟩,⟨hz0,hz.2⟩,hey,hez,H.2.1,H.1.trans HZ,H.2.2.1,H.2.2.2.trans HZ⟩

#print axioms q_le_half
#print axioms range_counterexample
#print axioms p_strict
#print axioms q_strict
#print axioms q_range
#print axioms p_exists
#print axioms forward_bounds
#print axioms corrected
end LeanMathProofs.Corrections.C0042
