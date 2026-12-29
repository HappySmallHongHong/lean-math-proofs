import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! Milev and Milev (2016), Theorem 2. https://files.ele-math.com/articles/jmi-10-94.pdf -/
namespace LeanMathProofs.Range0251_0300.N0258
open Set Filter Topology
noncomputable def w1 (x y z : ℝ) := x*y^3+y*z^3+z*x^3-x*y*z*(x+y+z)
noncomputable def w2 (x y z : ℝ) := x^2*y^2+y^2*z^2+z^2*x^2-x*y*z*(x+y+z)
noncomputable def w3 (x y z : ℝ) := x^3*y+y^3*z+z^3*x-x*y*z*(x+y+z)
noncomputable def F (a b c d x y z : ℝ) := a*w3 x y z+b*w1 x y z+c*w2 x y z+d*x*y*z*(x+y+z)
private theorem w3_sorted (m u v : ℝ) (hm : 0≤m) (hu : 0≤u) (hv : 0≤v) :
    0≤w3 m (m+u) (m+u+v) ∧ 0≤w3 m (m+u+v) (m+u) := by
  constructor
  · have h : w3 m (m+u) (m+u+v)=2*m^2*u^2+2*m^2*u*v+2*m^2*v^2+3*m*u^3+3*m*u^2*v+2*m*u*v^2+m*v^3+u^4+u^3*v := by unfold w3; ring
    rw [h]
    positivity
  · have h : w3 m (m+u+v) (m+u)=2*m^2*u^2+2*m^2*u*v+2*m^2*v^2+3*m*u^3+6*m*u^2*v+5*m*u*v^2+m*v^3+u^4+3*u^3*v+3*u^2*v^2+u*v^3 := by unfold w3; ring
    rw [h]
    positivity
private theorem w3_min (x y z : ℝ) (hx : 0≤x) (hxy : x≤y) (hxz : x≤z) : 0≤w3 x y z := by
  rcases le_total y z with hyz|hzy
  · convert (w3_sorted x (y-x) (z-y) hx (sub_nonneg.mpr hxy) (sub_nonneg.mpr hyz)).1 using 2 <;> ring
  · convert (w3_sorted x (z-x) (y-z) hx (sub_nonneg.mpr hxz) (sub_nonneg.mpr hzy)).2 using 2 <;> ring
private theorem w3_nonneg (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : 0≤w3 x y z := by
  by_cases hxy : x≤y
  · by_cases hxz : x≤z
    · exact w3_min x y z hx hxy hxz
    · have h := w3_min z x y hz (by linarith) (by linarith)
      unfold w3 at h ⊢
      linarith only [h]
  · by_cases hyz : y≤z
    · have h := w3_min y z x hy hyz (by linarith)
      unfold w3 at h ⊢
      linarith only [h]
    · have h := w3_min z x y hz (by linarith) (by linarith)
      unfold w3 at h ⊢
      linarith only [h]
private theorem pos_coeff (a b c : ℝ) (ha : 0<a) (hb : 0<b)
    (h : ∀ x y : ℝ, 0<x → 0<y → 0≤a*x^2+b*y^2+c*x*y) : 0≤c+2*Real.sqrt (a*b) := by
  have hx := Real.sqrt_pos.2 hb
  have hy := Real.sqrt_pos.2 ha
  have h0 := h (Real.sqrt b) (Real.sqrt a) hx hy
  rw [Real.sq_sqrt hb.le,Real.sq_sqrt ha.le] at h0
  have hs : Real.sqrt (a*b)=Real.sqrt b*Real.sqrt a := by rw [Real.sqrt_mul ha.le]; ring
  rw [hs]
  by_contra! hn
  have hh := mul_neg_of_neg_of_pos hn (mul_pos hx hy)
  nlinarith only [h0,hh,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le,
    show (Real.sqrt a*Real.sqrt b)^2=a*b by rw [mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le]]
theorem solution (a b c d : ℝ) :
    (∀ x y z : ℝ, 0≤x → 0≤y → 0≤z → 0≤F a b c d x y z) ↔
    0≤a ∧ 0≤b ∧ 0≤d ∧ 0≤c+2*Real.sqrt (a*b) := by
  constructor
  · intro h
    have hp (x y : ℝ) (hx : 0<x) (hy : 0<y) : 0≤a*x^2+b*y^2+c*x*y := by
      have h0 := h x y 0 hx.le hy.le le_rfl
      have he : F a b c d x y 0 = x*y*(a*x^2+b*y^2+c*x*y) := by unfold F w1 w2 w3; ring
      rw [he] at h0
      exact nonneg_of_mul_nonneg_right h0 (mul_pos hx hy)
    have hd : 0≤d := by
      have h0 := h 1 1 1 (by norm_num) (by norm_num) (by norm_num)
      norm_num [F,w1,w2,w3] at h0
      linarith
    have ha : 0≤a := by
      have hh : Continuous (fun t : ℝ => a*1^2+b*t^2+c*1*t) := by fun_prop
      have ht := hh.continuousAt (x := (0:ℝ)) |>.continuousWithinAt (s := Ioi (0:ℝ))
      have hn : ∀ᶠ t in 𝓝[>] (0:ℝ), 0≤a*1^2+b*t^2+c*1*t := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact hp 1 t zero_lt_one ht
      have hh' := ge_of_tendsto ht hn
      simpa using hh'
    have hb : 0≤b := by
      have hh : Continuous (fun t : ℝ => a*t^2+b*1^2+c*t*1) := by fun_prop
      have ht := hh.continuousAt (x := (0:ℝ)) |>.continuousWithinAt (s := Ioi (0:ℝ))
      have hn : ∀ᶠ t in 𝓝[>] (0:ℝ), 0≤a*t^2+b*1^2+c*t*1 := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact hp t 1 ht zero_lt_one
      have hh' := ge_of_tendsto ht hn
      simpa using hh'
    refine ⟨ha,hb,hd,?_⟩
    have hh : Continuous (fun t : ℝ => c+2*Real.sqrt ((a+t)*(b+t))) := by fun_prop
    have ht := hh.continuousAt (x := (0:ℝ)) |>.continuousWithinAt (s := Ioi (0:ℝ))
    have hn : ∀ᶠ t in 𝓝[>] (0:ℝ), 0≤c+2*Real.sqrt ((a+t)*(b+t)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0<t := ht
      apply pos_coeff (a+t) (b+t) c (by linarith) (by linarith)
      intro x y hx hy
      nlinarith [hp x y hx hy,mul_nonneg ht'.le (sq_nonneg x),mul_nonneg ht'.le (sq_nonneg y)]
    have hh' := ge_of_tendsto ht hn
    simpa using hh'
  · rintro ⟨ha,hb,hd,hc⟩ x y z hx hy hz
    have h3 := w3_nonneg x y z hx hy hz
    have h1 : 0≤w1 x y z := by
      have h := w3_nonneg x z y hx hz hy
      unfold w3 at h
      unfold w1
      linarith only [h]
    have h2 : 0≤w2 x y z := by
      unfold w2
      nlinarith [sq_nonneg (x*y-y*z),sq_nonneg (y*z-z*x),sq_nonneg (z*x-x*y)]
    have hprod : w2 x y z^2≤w3 x y z*w1 x y z := by
      have he : w3 x y z*w1 x y z-w2 x y z^2=x*y*z*(x+y+z)*(x^2+y^2+z^2-x*y-y*z-z*x)^2 := by unfold w1 w2 w3; ring
      have hn : 0≤x*y*z*(x+y+z)*(x^2+y^2+z^2-x*y-y*z-z*x)^2 := by positivity
      linarith
    have hmain : 2*Real.sqrt (a*b)*w2 x y z ≤ a*w3 x y z+b*w1 x y z := by
      have hk : 0≤a*w3 x y z+b*w1 x y z := by positivity
      have hl : 0≤2*Real.sqrt (a*b)*w2 x y z := by positivity
      have hs := Real.sq_sqrt (mul_nonneg ha hb)
      have hh := mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hprod)
      have he : (2*Real.sqrt (a*b)*w2 x y z)^2 = 4*(a*b)*(w2 x y z)^2 := by ring_nf; rw [hs]
      have hsq : (2*Real.sqrt (a*b)*w2 x y z)^2 ≤ (a*w3 x y z+b*w1 x y z)^2 := by
        rw [he]
        nlinarith only [hh,sq_nonneg (a*w3 x y z-b*w1 x y z)]
      nlinarith
    have hc' := mul_nonneg hc h2
    have hd' : 0≤d*x*y*z*(x+y+z) := by positivity
    unfold F
    nlinarith only [hmain,hc',hd']
#print axioms solution
end LeanMathProofs.Range0251_0300.N0258
