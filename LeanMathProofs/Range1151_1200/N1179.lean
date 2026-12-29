import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/- Chesneau–Pečarić, OMA 10(1) (2026), Theorem 3, §2.2,
DOI 10.30538/psrp-oma2026.0188. A nonnegative convex transform tending to zero is
antitone on the positive half-line, removing the need for differentiability. -/
namespace LeanMathProofs.Range1151_1200.N1179
open Set Filter MeasureTheory
open scoped Topology
noncomputable def T (a b n : ℝ) (f g : ℝ → ℝ) (t : ℝ) :=
  ∫ x in a..b, f x ^ n * g (t*x)

theorem antitone_convex_vanishing (F : ℝ → ℝ)
    (hc : ConvexOn ℝ (Ioi 0) F) (hn : ∀ t>0, 0≤F t)
    (ht : Tendsto F atTop (𝓝 0)) :
    AntitoneOn F (Ioi 0) := by
  intro x hx y hy hxy
  by_contra! h
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hxy' : x < y := lt_of_le_of_ne hxy (by intro he; subst y; exact lt_irrefl _ h)
  have hpos : 0 < F y := (hn x hx').trans_lt h
  have hev : ∀ᶠ z : ℝ in atTop, F z < F y :=
    ht.eventually (gt_mem_nhds hpos)
  have hbig : ∀ᶠ z : ℝ in atTop, y<z := eventually_gt_atTop y
  obtain ⟨z,hz,hzy⟩ := (hev.and hbig).exists
  have hxz : x<z := hxy'.trans hzy
  let p := (z-y)/(z-x)
  let q := (y-x)/(z-x)
  have hp : 0≤p := div_nonneg (sub_nonneg.mpr hzy.le) (sub_nonneg.mpr hxz.le)
  have hq : 0≤q := div_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hxz.le)
  have hpq : p+q=1 := by dsimp [p,q]; field_simp [ne_of_gt (sub_pos.mpr hxz)]
  have hpqxy : p*x+q*z=y := by dsimp [p,q]; field_simp [ne_of_gt (sub_pos.mpr hxz)]; ring
  have hF := hc.2 hx (show z∈Ioi 0 from hy'.trans hzy) hp hq hpq
  simp only [smul_eq_mul] at hF
  rw [hpqxy] at hF
  have hp' : 0<p := div_pos (sub_pos.mpr hzy) (sub_pos.mpr hxz)
  have ht1 := mul_lt_mul_of_pos_left h hp'
  have ht2 := mul_le_mul_of_nonneg_left hz.le hq
  nlinarith [congrArg (fun v : ℝ => v*F y) hpq]

theorem solution (a b n : ℝ) (hab : a≤b) (ha : 0≤a) (f g : ℝ → ℝ)
    (hg : ConvexOn ℝ (Ici 0) g) (hg0 : ∀ x≥0, 0≤g x)
    (hint : ∀ t>0, IntervalIntegrable (fun x => f x ^ n * g (t*x)) volume a b)
    (hf0 : ∀ x≥0, 0≤f x) (ht : Tendsto (T a b n f g) atTop (𝓝 0))
    (u v : ℝ) (hu : 0<u) (hv : 0<v) :
    T a b n f g (u+v) ≤ T a b n f g u + T a b n f g v := by
  have hnonneg : ∀ t>0, 0 ≤ T a b n f g t := by
    intro t ht'
    apply intervalIntegral.integral_nonneg hab
    intro x hx
    exact mul_nonneg (Real.rpow_nonneg (hf0 x (ha.trans hx.1)) _) (hg0 _ (mul_nonneg ht'.le (ha.trans hx.1)))
  have hconv : ConvexOn ℝ (Ioi 0) (T a b n f g) := by
    refine ⟨convex_Ioi _,?_⟩
    intro s hs t ht' p q hp hq hpq
    change 0<s at hs
    change 0<t at ht'
    change T a b n f g (p*s+q*t) ≤ p*T a b n f g s+q*T a b n f g t
    have hpos : 0<p*s+q*t := by
      rcases eq_or_lt_of_le hp with h|h
      · have hq' : q=1 := by linarith
        rw [← h,hq']
        simpa using ht'
      · exact add_pos_of_pos_of_nonneg (mul_pos h hs) (mul_nonneg hq ht'.le)
    have hsI := hint s hs
    have htI := hint t ht'
    unfold T
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hsI.const_mul p) (htI.const_mul q)]
    apply intervalIntegral.integral_mono_on hab (hint _ hpos) ((hsI.const_mul p).add (htI.const_mul q))
    intro x hx
    have hx0 : 0≤x := ha.trans hx.1
    have h := hg.2 (show s*x∈Ici 0 from mul_nonneg hs.le hx0)
      (show t*x∈Ici 0 from mul_nonneg ht'.le hx0) hp hq hpq
    simp only [smul_eq_mul] at h
    rw [show (p*s+q*t)*x=p*(s*x)+q*(t*x) by ring]
    have hh := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (hf0 x hx0) n)
    convert hh using 1; ring
  have hanti := antitone_convex_vanishing _ hconv hnonneg ht
  have h := hanti (show u∈Ioi 0 from hu) (show u+v∈Ioi 0 from add_pos hu hv) (by linarith : u≤u+v)
  linarith [hnonneg v hv]
end LeanMathProofs.Range1151_1200.N1179
#print axioms LeanMathProofs.Range1151_1200.N1179.antitone_convex_vanishing
#print axioms LeanMathProofs.Range1151_1200.N1179.solution
