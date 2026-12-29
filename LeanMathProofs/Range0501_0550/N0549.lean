import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic
/- Lahwate, Ighachane, El Moutawakil, DOI 10.7153/jmi-2025-19-34,
   Theorem 3.4, pp.550–551. -/
namespace LeanMathProofs.Range0501_0550.N0549
open Set
private theorem pair {φ : ℝ→ℝ} {J : Set ℝ} (hφ : ConvexOn ℝ J φ) (hm : MonotoneOn φ J)
    {a b c d : ℝ} (ha : a∈J) (hb : b∈J) (hc : c∈J) (hd : d∈J)
    (hmax : a≤c) (hmax' : b≤c) (hs : a+b≤c+d) :
    φ a+φ b≤φ c+φ d := by
  by_cases ha' : a≤d
  · linarith [hm ha hd ha',hm hb hc hmax']
  by_cases hb' : b≤d
  · linarith [hm hb hd hb',hm ha hc hmax]
  have hdc : d<c := (lt_of_not_ge ha').trans_le hmax
  let s := (a-d)/(c-d)
  let t := (b-d)/(c-d)
  have hD : 0<c-d := sub_pos.mpr hdc
  have hs0 : 0≤s := div_nonneg (by linarith) hD.le
  have ht0 : 0≤t := div_nonneg (by linarith) hD.le
  have hs1 : s≤1 := (div_le_iff₀ hD).mpr (by linarith)
  have ht1 : t≤1 := (div_le_iff₀ hD).mpr (by linarith)
  have H1 := hφ.2 hc hd hs0 (sub_nonneg.mpr hs1) (by ring : s+(1-s)=1) -- weight expression adjusted below
  have H2 := hφ.2 hc hd ht0 (sub_nonneg.mpr ht1) (by ring : t+(1-t)=1)
  simp only [smul_eq_mul] at H1 H2
  have h1 : s*c+(1-s)*d=a := by unfold s; field_simp [hD.ne']; ring
  have h2 : t*c+(1-t)*d=b := by unfold t; field_simp [hD.ne']; ring
  rw [h1] at H1
  rw [h2] at H2
  have hst : s+t≤1 := by
    dsimp [s,t]; rw [← add_div]
    apply (div_le_iff₀ hD).mpr
    linarith
  have hφdc := hm hd hc hdc.le
  have H := mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hφdc)
  nlinarith

def MConvex (f : ℝ→ℝ) (m B : ℝ) : Prop :=
  ∀ x∈Set.Icc 0 B, ∀ y∈Set.Icc 0 B, ∀ t∈Set.Icc 0 1,
    f (t*x+m*(1-t)*y)≤t*f x+m*(1-t)*f y

noncomputable def A (f : ℝ→ℝ) (m u v t : ℝ) := t*f u+m*(1-t)*f v
noncomputable def Z (f : ℝ→ℝ) (m u v t : ℝ) := f (t*u+m*(1-t)*v)

private theorem first {f φ : ℝ→ℝ} {J : Set ℝ} {m B u v k e : ℝ}
    (hm : m∈Set.Icc 0 1) (hf : MConvex f m B) (hfp : ∀ x∈Set.Icc 0 B,0≤f x)
    (hu : u∈Set.Icc 0 B) (hv : v∈Set.Icc 0 B) (hk : 0≤k) (hke : k≤e)
    (he : 0<e) (he1 : e≤1) (hφ : ConvexOn ℝ J φ) (hφm : MonotoneOn φ J)
    (hJ : A f m u v k∈J ∧ (k/e)*Z f m u v e∈J ∧ Z f m u v k∈J ∧ (k/e)*A f m u v e∈J) :
    φ (Z f m u v k)+φ ((k/e)*A f m u v e)-φ ((k/e)*Z f m u v e)≤φ (A f m u v k) := by
  have hMem : e*u+m*(1-e)*v∈Set.Icc 0 B := by
    have hB : 0≤B := hu.1.trans hu.2
    have H1 : e*u≤e*B := mul_le_mul_of_nonneg_left hu.2 he.le
    have H2 : m*v≤B := (mul_le_mul_of_nonneg_right hm.2 hv.1).trans (by simpa using hv.2)
    have H3 := mul_le_mul_of_nonneg_left H2 (sub_nonneg.mpr he1)
    constructor
    · have hM := hm.1; have hU := hu.1; have hV := hv.1; have hE := sub_nonneg.mpr he1
      positivity
    · nlinarith
  have hk0 : 0≤k/e := div_nonneg hk he.le
  have hk1 : k/e≤1 := (div_le_iff₀ he).mpr (by simpa using hke)
  have H := hf (e*u+m*(1-e)*v) hMem v hv (k/e) ⟨hk0,hk1⟩
  have hEq : k/e*(e*u+m*(1-e)*v)+m*(1-k/e)*v=k*u+m*(1-k)*v := by field_simp [he.ne']; ring
  rw [hEq] at H
  have hC : Z f m u v k≤A f m u v k := hf u hu v hv k ⟨hk,hke.trans he1⟩
  have hD : (k/e)*A f m u v e≤A f m u v k := by
    have h := mul_nonneg (mul_nonneg hm.1 (sub_nonneg.mpr hk1)) (hfp v hv)
    have heq : A f m u v k-(k/e)*A f m u v e=m*(1-k/e)*f v := by unfold A; field_simp [he.ne']; ring
    linarith
  have hsum : Z f m u v k+(k/e)*A f m u v e≤A f m u v k+(k/e)*Z f m u v e := by
    have heq : A f m u v k-(k/e)*A f m u v e=m*(1-k/e)*f v := by unfold A; field_simp [he.ne']; ring
    change Z f m u v k≤k/e*Z f m u v e+m*(1-k/e)*f v at H
    linarith
  have H' := pair hφ hφm hJ.2.2.1 hJ.2.2.2 hJ.1 hJ.2.1 hC hD hsum
  linarith
theorem solution {f φ : ℝ→ℝ} {J : Set ℝ} {m B u v k e : ℝ}
    (hm : m∈Set.Icc 0 1) (hf : MConvex f m B) (hfp : ∀ x∈Set.Icc 0 B,0≤f x)
    (hu : u∈Set.Icc 0 B) (hv : v∈Set.Icc 0 B) (hk : 0≤k) (hke : k≤e)
    (he : 0<e) (he1 : e<1) (hφ : ConvexOn ℝ J φ) (hφm : MonotoneOn φ J)
    (hJ : A f m u v k∈J ∧ (k/e)*Z f m u v e∈J ∧ Z f m u v k∈J ∧ (k/e)*A f m u v e∈J)
    (hJ'' : A f m v u (1-k)∈J ∧ Z f m v u (1-k)∈J ∧ ((1-k)/(1-e))*A f m v u (1-e)∈J ∧ ((1-k)/(1-e))*Z f m v u (1-e)∈J) :
    φ (Z f m u v k)+φ ((k/e)*A f m u v e)-φ ((k/e)*Z f m u v e)≤φ (A f m u v k) ∧
    φ (A f m v u (1-k))≤φ (Z f m v u (1-k))+
      φ (((1-k)/(1-e))*A f m v u (1-e))-φ (((1-k)/(1-e))*Z f m v u (1-e)) := by
  refine ⟨first hm hf hfp hu hv hk hke he he1.le hφ hφm hJ,?_⟩
  -- Direct majorization after the weights are exchanged.
  let K := 1-k
  let T := 1-e
  have hK : 0<K := by dsimp [K]; linarith
  have hT : 0<T := by dsimp [T]; linarith
  have hKT : T≤K := by dsimp [K,T]; linarith
  have hK1 : K≤1 := by dsimp [K]; linarith
  have hZK : Z f m v u K≤A f m v u K := hf v hv u hu K ⟨hK.le,hK1⟩
  have hZT : Z f m v u T≤A f m v u T := hf v hv u hu T ⟨hT.le,hKT.trans hK1⟩
  -- Establish the untransformed reverse by the same nesting identity.
  have hMem : K*v+m*(1-K)*u∈Set.Icc 0 B := by
    have hU := hu.1
    have hV := hv.1
    have hM := hm.1
    have hK0 := hK.le
    have hK' := sub_nonneg.mpr hK1
    have H1 := mul_le_mul_of_nonneg_left hv.2 hK.le
    have H2 : m*u≤B := (mul_le_mul_of_nonneg_right hm.2 hu.1).trans (by simpa using hu.2)
    have H3 := mul_le_mul_of_nonneg_left H2 hK'
    exact ⟨by positivity,by nlinarith⟩
  have H := hf _ hMem u hu (T/K) ⟨div_nonneg hT.le hK.le,(div_le_iff₀ hK).mpr (by simpa using hKT)⟩
  have hEq : T/K*(K*v+m*(1-K)*u)+m*(1-T/K)*u=T*v+m*(1-T)*u := by field_simp [hK.ne']; ring
  rw [hEq] at H
  have hH : Z f m v u T≤T/K*Z f m v u K+m*(1-T/K)*f u := H
  have H' := mul_le_mul_of_nonneg_left hH (div_nonneg hK.le hT.le)
  have hEq' : K/T*(T/K*Z f m v u K+m*(1-T/K)*f u)=
      Z f m v u K+ m*(K/T-1)*f u := by field_simp [hK.ne',hT.ne']; ring
  rw [hEq'] at H'
  have hEq'' : K/T*A f m v u T-A f m v u K=m*(K/T-1)*f u := by unfold A; field_simp [hT.ne']; ring
  have hdom : A f m v u K≤K/T*A f m v u T := by
    have hrat : 1≤K/T := (le_div_iff₀ hT).mpr (by simpa using hKT)
    have hh := mul_nonneg (mul_nonneg hm.1 (sub_nonneg.mpr hrat)) (hfp u hu)
    linarith
  have hs : A f m v u K+K/T*Z f m v u T≤K/T*A f m v u T+Z f m v u K := by linarith
  have hZdom := mul_le_mul_of_nonneg_left hZT (div_nonneg hK.le hT.le)
  have Hfinal := pair hφ hφm hJ''.1 hJ''.2.2.2 hJ''.2.2.1 hJ''.2.1 hdom hZdom hs
  change φ (A f m v u K)≤φ (Z f m v u K)+φ (K/T*A f m v u T)-φ (K/T*Z f m v u T)
  linarith
#print axioms solution
end LeanMathProofs.Range0501_0550.N0549
