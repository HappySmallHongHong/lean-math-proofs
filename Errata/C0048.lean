import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic

/- Ren (2026), JMI 20, Thm2.6 p1153, missing denominator condition.
We prove the denominator-free form for the convex interpolation parameter,
which is f composed with the p-mean path on its domain. -/
namespace LeanMathProofs.Corrections.C0048
open Set

def chord (g : ℝ → ℝ) (t : ℝ) := (1-t)*g 0+t*g 1
def rawGap (g : ℝ → ℝ) (t : ℝ) := chord g t-g t
def gap (φ g : ℝ → ℝ) (t : ℝ) := φ (chord g t)-φ (g t)

theorem affine_convex (m c : ℝ) : ConvexOn ℝ (Icc 0 1) (fun x : ℝ=>m*x+c) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  change m*(a*x+b*y)+c ≤ a*(m*x+c)+b*(m*y+c)
  have he : a*(m*x+c)+b*(m*y+c) = m*(a*x+b*y)+(a+b)*c := by ring
  rw [he,hab,one_mul]
  
theorem affine_example_increasing :
    StrictMonoOn (fun x : ℝ=>1+x) (Icc 0 1) ∧
    ∀ t : ℝ, gap id (fun x=>1+x) t=0 := by
  constructor
  · intro x hx y hy h; change 1+x<1+y; linarith
  · intro t; unfold gap chord; simp; ring

theorem affine_example_decreasing :
    StrictAntiOn (fun x : ℝ=>2-x) (Icc 0 1) ∧
    ∀ t : ℝ, gap id (fun x=>2-x) t=0 := by
  constructor
  · intro x hx y hy h; change 2-y<2-x; linarith
  · intro t; unfold gap chord; simp; ring

theorem raw_nonneg (g : ℝ → ℝ) (hg : ConvexOn ℝ (Icc 0 1) g) {t : ℝ} (ht : t ∈ Icc 0 1) :
    0≤rawGap g t := by
  have h := hg.2 (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num)
    (show 0≤1-t by linarith [ht.2]) ht.1 (show 1-t+t=1 by ring)
  simp [smul_eq_mul] at h
  unfold rawGap chord
  linarith

theorem raw_bounds (g : ℝ → ℝ) (hg : ConvexOn ℝ (Icc 0 1) g)
    (v e : ℝ) (hv : 0<v) (hve : v≤e) (he : e<1) :
    v*rawGap g e ≤ e*rawGap g v ∧ (1-e)*rawGap g v≤(1-v)*rawGap g e := by
  have hev : 0<e := lt_of_lt_of_le hv hve
  have hv1 : v<1 := lt_of_le_of_lt hve he
  have hd : 0<1-v := by linarith
  let a := v/e
  have ha : 0≤a := div_nonneg hv.le hev.le
  have ha1 : a≤1 := (div_le_one hev).mpr hve
  have h₁ := hg.2 (show (0:ℝ)∈Icc 0 1 by norm_num) (show e∈Icc 0 1 from ⟨hev.le,he.le⟩)
    (show 0≤1-a by linarith) ha (show 1-a+a=1 by ring)
  simp only [smul_eq_mul] at h₁
  rw [show (1-a)*0+a*e=v by dsimp [a];field_simp [ne_of_gt hev]] at h₁
  have h₁m := mul_le_mul_of_nonneg_left h₁ hev.le
  rw [show e*((1-a)*g 0+a*g e)=(e-v)*g 0+v*g e by dsimp [a];field_simp [ne_of_gt hev]] at h₁m
  let b := (e-v)/(1-v)
  have hb : 0≤b := div_nonneg (sub_nonneg.mpr hve) hd.le
  have hb1 : b≤1 := (div_le_one hd).mpr (by linarith)
  have h₂ := hg.2 (show v∈Icc 0 1 from ⟨hv.le,hv1.le⟩) (show (1:ℝ)∈Icc 0 1 by norm_num)
    (show 0≤1-b by linarith) hb (show 1-b+b=1 by ring)
  simp only [smul_eq_mul] at h₂
  rw [show (1-b)*v+b*1=e by dsimp [b];field_simp [ne_of_gt hd];ring] at h₂
  have h₂m := mul_le_mul_of_nonneg_left h₂ hd.le
  rw [show (1-v)*((1-b)*g v+b*g 1)=(1-e)*g v+(e-v)*g 1 by dsimp [b];field_simp [ne_of_gt hd]] at h₂m
  unfold rawGap chord
  exact ⟨by linarith,by linarith⟩

theorem secants (J : Set ℝ) (φ : ℝ → ℝ) (hφ : ConvexOn ℝ J φ)
    (a b c d : ℝ) (ha : a∈J) (hb : b∈J) (hc : c∈J) (hd : d∈J)
    (hab : a<b) (hcd : c<d) (hac : a≤c) (hbd : b≤d) :
    (φ b-φ a)/(b-a)≤(φ d-φ c)/(d-c) := by
  have had : a<d := hab.trans_le hbd
  have h₁ := hφ.secant_mono ha hb hd (ne_of_gt hab) (ne_of_gt had) hbd
  have h₂ := hφ.secant_mono hd ha hc (ne_of_lt had) (ne_of_lt hcd) hac
  have he (x y : ℝ) : (φ x-φ y)/(x-y)=(φ y-φ x)/(y-x) := by
    rw [←neg_div_neg_eq];ring_nf
  rw [he a d,he c d] at h₂
  exact h₁.trans h₂

theorem scaled_gaps (J : Set ℝ) (φ : ℝ → ℝ) (hφ : ConvexOn ℝ J φ) (hmono : MonotoneOn φ J)
    (a b c d A B : ℝ) (ha : a∈J) (hb : b∈J) (hc : c∈J) (hd : d∈J)
    (hab : a≤b) (hcd : c≤d) (hac : a≤c) (hbd : b≤d)
    (hA : 0≤A) (hB : 0<B) (hscale : B*(b-a)≤A*(d-c)) :
    B*(φ b-φ a) ≤ A*(φ d-φ c) := by
  have hφcd : 0≤φ d-φ c := sub_nonneg.mpr (hmono hc hd hcd)
  rcases eq_or_lt_of_le hab with rfl|hab
  · simp;exact mul_nonneg hA hφcd
  rcases eq_or_lt_of_le hcd with rfl|hcd
  · exfalso; nlinarith [mul_pos hB (sub_pos.mpr hab)]
  have hsec := secants J φ hφ a b c d ha hb hc hd hab hcd hac hbd
  have hcross := (div_le_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hcd)).mp hsec
  have h1 : (B*(φ b-φ a))*(d-c) ≤ (A*(φ d-φ c))*(d-c) := by
    calc
      _ = B*((φ b-φ a)*(d-c)) := by ring
      _ ≤ B*((φ d-φ c)*(b-a)) := mul_le_mul_of_nonneg_left hcross hB.le
      _ = (φ d-φ c)*(B*(b-a)) := by ring
      _ ≤ (φ d-φ c)*(A*(d-c)) := mul_le_mul_of_nonneg_left hscale hφcd
      _ = _ := by ring
  exact le_of_mul_le_mul_right h1 (sub_pos.mpr hcd)

theorem corrected_increasing (J : Set ℝ) (φ g : ℝ → ℝ) (hφ : ConvexOn ℝ J φ)
    (hm : MonotoneOn φ J) (hg : ConvexOn ℝ (Icc 0 1) g) (hgm : MonotoneOn g (Icc 0 1))
    (v e : ℝ) (hv : 0<v) (hve : v≤e) (he : e<1)
    (hvJ : g v∈J) (heJ : g e∈J) (hcvJ : chord g v∈J) (hceJ : chord g e∈J) :
    (1-e)*gap φ g v≤(1-v)*gap φ g e := by
  have hvI : v∈Icc 0 1 := ⟨hv.le,(hve.trans he.le)⟩
  have heI : e∈Icc 0 1 := ⟨hv.le.trans hve,he.le⟩
  have hab := raw_nonneg g hg hvI
  have hcd := raw_nonneg g hg heI
  have hraw := (raw_bounds g hg v e hv hve he).2
  have h01 := hgm (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num) (by norm_num)
  have hch : chord g v≤chord g e := by unfold chord;nlinarith [mul_nonneg (sub_nonneg.mpr hve) (sub_nonneg.mpr h01)]
  exact scaled_gaps J φ hφ hm (g v) (chord g v) (g e) (chord g e) (1-v) (1-e)
    hvJ hcvJ heJ hceJ (sub_nonneg.mp hab) (sub_nonneg.mp hcd) (hgm hvI heI hve) hch (by linarith) (by linarith) hraw

theorem corrected_decreasing (J : Set ℝ) (φ g : ℝ → ℝ) (hφ : ConvexOn ℝ J φ)
    (hm : MonotoneOn φ J) (hg : ConvexOn ℝ (Icc 0 1) g) (hgm : AntitoneOn g (Icc 0 1))
    (v e : ℝ) (hv : 0<v) (hve : v≤e) (he : e<1)
    (hvJ : g v∈J) (heJ : g e∈J) (hcvJ : chord g v∈J) (hceJ : chord g e∈J) :
    v*gap φ g e≤e*gap φ g v := by
  have hvI : v∈Icc 0 1 := ⟨hv.le,hve.trans he.le⟩
  have heI : e∈Icc 0 1 := ⟨hv.le.trans hve,he.le⟩
  have hab := raw_nonneg g hg heI
  have hcd := raw_nonneg g hg hvI
  have hraw := (raw_bounds g hg v e hv hve he).1
  have h01 := hgm (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num) (by norm_num)
  have hch : chord g e≤chord g v := by unfold chord;nlinarith [mul_nonneg (sub_nonneg.mpr hve) (sub_nonneg.mpr h01)]
  exact scaled_gaps J φ hφ hm (g e) (chord g e) (g v) (chord g v) e v
    heJ hceJ hvJ hcvJ (sub_nonneg.mp hab) (sub_nonneg.mp hcd) (hgm hvI heI hve) hch (hv.le.trans hve) hv hraw

theorem ratio_increasing (X Y v e : ℝ) (hY : 0<Y) (he : e<1) :
    X/Y≤(1-v)/(1-e) ↔ (1-e)*X≤(1-v)*Y := by
  rw [div_le_div_iff₀ hY (sub_pos.mpr he)]
  constructor <;> intro h <;> linarith

theorem ratio_decreasing (X Y v e : ℝ) (hY : 0<Y) (he : 0<e) :
    v/e≤X/Y ↔ v*Y≤e*X := by
  rw [div_le_div_iff₀ he hY]
  constructor <;> intro h <;> linarith

theorem decreasing_totalized_counterexample :
    gap id (fun x : ℝ=>2-x) (1/2) = 0 ∧
    ¬ ((1/4:ℝ)/(1/2) ≤ gap id (fun x : ℝ=>2-x) (1/4) / gap id (fun x : ℝ=>2-x) (1/2)) := by
  rw [affine_example_decreasing.2,affine_example_decreasing.2]
  norm_num

#print axioms decreasing_totalized_counterexample
#print axioms affine_convex
#print axioms affine_example_increasing
#print axioms affine_example_decreasing
#print axioms raw_bounds
#print axioms secants
#print axioms scaled_gaps
#print axioms corrected_increasing
#print axioms corrected_decreasing
#print axioms ratio_increasing
#print axioms ratio_decreasing
end LeanMathProofs.Corrections.C0048
