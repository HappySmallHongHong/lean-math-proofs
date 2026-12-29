import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic
/- DOI 10.7153/jmi-2026-20-16, Theorem 2.2, pp.252–253.
   Cross-multiplied form remains well-defined for a zero Jensen gap. -/
namespace LeanMathProofs.Range0401_0450.N0442
open Set
noncomputable def chord (f : ℝ→ℝ) (x : ℝ) := (1-x)*f 0+x*f 1
noncomputable def gap (f : ℝ→ℝ) (m : ℕ) (x : ℝ) := (chord f x)^m-(f x)^m

private theorem lift_power {a b c d u v : ℝ}
    (hb : 0≤b) (hba : b≤a) (hd : 0≤d) (hdc : d≤c)
    (hac : a≤c) (hbd : b≤d) (hu : 0≤u) (_hv : 0≤v)
    (h : u*(a-b)≤v*(c-d)) (m : ℕ) :
    u*(a^m-b^m)≤v*(c^m-d^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := pow_le_pow_left₀ (hb.trans hba) hac m
    have h2 : 0≤u*(a-b) := mul_nonneg hu (sub_nonneg.mpr hba)
    have h3 : 0≤u*(a^m-b^m) := mul_nonneg hu (sub_nonneg.mpr (pow_le_pow_left₀ hb hba m))
    have h4 := mul_le_mul h1 h h2 (pow_nonneg (hd.trans hdc) m)
    have h5 := mul_le_mul hbd ih h3 hd
    simp only [pow_succ]
    nlinarith

theorem solution {f : ℝ→ℝ} (hf : ConvexOn ℝ (Icc 0 1) f)
    (hn : ∀ x∈Icc (0:ℝ) 1, 0≤f x) (m : ℕ) {a b : ℝ}
    (ha : 0<a) (hab : a≤b) (hb : b<1) :
    (MonotoneOn f (Icc 0 1) → (1-b)*gap f m a≤(1-a)*gap f m b) ∧
    (AntitoneOn f (Icc 0 1) → a*gap f m b≤b*gap f m a) := by
  have aM : a∈Icc (0:ℝ) 1 := ⟨ha.le,hab.trans hb.le⟩
  have bM : b∈Icc (0:ℝ) 1 := ⟨ha.le.trans hab,hb.le⟩
  have zM : (0:ℝ)∈Icc 0 1 := by norm_num
  have oM : (1:ℝ)∈Icc 0 1 := by norm_num
  have hc (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : f x≤chord f x := by
    have h := hf.2 zM oM (sub_nonneg.mpr hx.2) hx.1 (by ring : 1-x+x=1)
    simpa [chord,smul_eq_mul] using h
  have hleft : (1-b)*(chord f a-f a)≤(1-a)*(chord f b-f b) := by
    let u := (1-b)/(1-a)
    have hu : 0≤u := div_nonneg (by linarith) (by linarith)
    have hu1 : u≤1 := (div_le_iff₀ (by linarith : 0<1-a)).mpr (by linarith)
    have h := hf.2 aM oM hu (sub_nonneg.mpr hu1) (by ring : u+(1-u)=1)
    simp only [smul_eq_mul,mul_one] at h
    have harg : u*a+(1-u)=b := by dsimp [u]; field_simp [show 1-a ≠ 0 by linarith]; ring
    rw [harg] at h
    have H := mul_le_mul_of_nonneg_right h (by linarith : 0≤1-a)
    have hcoeff : u*(1-a)=1-b := by dsimp [u]; field_simp [show 1-a ≠ 0 by linarith]
    have he : (u*f a+(1-u)*f 1)*(1-a)=(1-b)*f a+(b-a)*f 1 := by
      calc
        _ = (u*(1-a))*f a+((1-u)*(1-a))*f 1 := by ring
        _ = _ := by rw [hcoeff, show (1-u)*(1-a)=b-a by nlinarith]
    rw [he] at H
    unfold chord
    nlinarith
  have hright : a*(chord f b-f b)≤b*(chord f a-f a) := by
    let u := a/b
    have hb' : 0<b := ha.trans_le hab
    have hu : 0≤u := div_nonneg ha.le hb'.le
    have hu1 : u≤1 := (div_le_iff₀ hb').mpr (by simpa using hab)
    have h := hf.2 zM bM (sub_nonneg.mpr hu1) hu (by ring : 1-u+u=1)
    simp only [smul_eq_mul,mul_zero,zero_add] at h
    have harg : u*b=a := by dsimp [u]; field_simp
    rw [harg] at h
    have H := mul_le_mul_of_nonneg_right h hb'.le
    have he : ((1-u)*f 0+u*f b)*b=(b-a)*f 0+a*f b := by
      calc
        _ = ((1-u)*b)*f 0+(u*b)*f b := by ring
        _ = _ := by rw [harg,show (1-u)*b=b-a by nlinarith]
    rw [he] at H
    unfold chord
    nlinarith
  constructor
  · intro hm
    have h01 := hm zM oM (by norm_num)
    have hc' : chord f a≤chord f b := by unfold chord; nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h01)]
    exact lift_power (hn a aM) (hc a aM) (hn b bM) (hc b bM) hc' (hm aM bM hab)
      (by linarith) (by linarith) hleft m
  · intro hm
    have h01 := hm zM oM (by norm_num)
    have hc' : chord f b≤chord f a := by unfold chord; nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h01)]
    exact lift_power (hn b bM) (hc b bM) (hn a aM) (hc a aM) hc' (hm aM bM hab)
      ha.le (ha.le.trans hab) hright m

theorem ratio {f : ℝ→ℝ} (hf : ConvexOn ℝ (Icc 0 1) f)
    (hn : ∀ x∈Icc (0:ℝ) 1, 0≤f x) (m : ℕ) {a b : ℝ}
    (ha : 0<a) (hab : a≤b) (hb : b<1) (hgap : 0<gap f m b) :
    (MonotoneOn f (Icc 0 1) → gap f m a/gap f m b≤(1-a)/(1-b)) ∧
    (AntitoneOn f (Icc 0 1) → a/b≤gap f m a/gap f m b) := by
  have H := solution hf hn m ha hab hb
  constructor
  · intro h
    apply (div_le_div_iff₀ hgap (by linarith : 0<1-b)).mpr
    linarith [H.1 h]
  · intro h
    apply (div_le_div_iff₀ (ha.trans_le hab) hgap).mpr
    linarith [H.2 h]
#print axioms solution
#print axioms ratio
end LeanMathProofs.Range0401_0450.N0442
