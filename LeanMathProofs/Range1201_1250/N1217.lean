import Mathlib.Tactic
import Mathlib.Data.Real.Sqrt
namespace LeanMathProofs.Range1201_1250.N1217
/-! Shi and Wu, JMI 7 (2013), Lemma 2.1 p184. Formula-based side lengths
for medians and m₂; exact ordered triangle proposition. -/
noncomputable def semi (a b c : ℝ) := (a+b+c)/2
noncomputable def median (a b c : ℝ) := Real.sqrt ((2*b^2+2*c^2-a^2)/4)
noncomputable def m₂ (a b c : ℝ) := Real.sqrt (2*a^2+(b+c)^2/4)/2
theorem lemma21 (a b c : ℝ) (hc : 0<c) (hcb : c≤b) (hba : b≤a)
    (_ht : a<b+c) :
    (m₂ a b c + median b a c)*(m₂ a b c+median c a b) ≥
    semi a b c*(a+2*Real.sqrt ((semi a b c-b)*(semi a b c-c))) := by
  let s := semi a b c
  let p := Real.sqrt (a*s/2)
  let q := Real.sqrt (s*(s-b))
  let r := Real.sqrt (s*(s-c))
  have ha : 0<a := by linarith
  have hs : 0<s := by dsimp [s,semi]; linarith
  have hb : 0<b := by linarith
  have hsb : 0<s-b := by dsimp [s,semi]; linarith
  have hsc : 0<s-c := by dsimp [s,semi]; linarith
  have hp : 0≤p := Real.sqrt_nonneg _
  have hq : 0≤q := Real.sqrt_nonneg _
  have hr : 0≤r := Real.sqrt_nonneg _
  have hp2 : p^2=a*s/2 := Real.sq_sqrt (by positivity)
  have hq2 : q^2=s*(s-b) := Real.sq_sqrt (by positivity)
  have hr2 : r^2=s*(s-c) := Real.sq_sqrt (by positivity)
  have hqp : q≤p := by
    have he : s-b≤a/2 := by dsimp [s,semi]; linarith
    nlinarith [mul_le_mul_of_nonneg_left he hs.le]
  have hpr : p≤r := by
    have he : a/2≤s-c := by dsimp [s,semi]; linarith
    nlinarith [mul_le_mul_of_nonneg_left he hs.le]
  have hqr : q*r=s*Real.sqrt ((s-b)*(s-c)) := by
    dsimp [q,r]
    rw [Real.sqrt_mul hs.le,Real.sqrt_mul hs.le]
    calc
      Real.sqrt s*Real.sqrt (s-b)*(Real.sqrt s*Real.sqrt (s-c)) =
          (Real.sqrt s)^2*(Real.sqrt (s-b)*Real.sqrt (s-c)) := by ring
      _ = _ := by rw [Real.sq_sqrt hs.le, ← Real.sqrt_mul hsb.le]
  have hm₂ : p≤m₂ a b c := by
    have hx : 0≤2*a^2+(b+c)^2/4 := by positivity
    have hxs := Real.sq_sqrt hx
    have hxn : 0≤Real.sqrt (2*a^2+(b+c)^2/4) := Real.sqrt_nonneg _
    have he : 2*a^2+(b+c)^2/4-4*(a*s/2)=(2*a-b-c)^2/4 := by dsimp [s,semi]; ring
    unfold m₂
    nlinarith [sq_nonneg (2*a-b-c)]
  have hmb : q≤median b a c := by
    have he : (2*a^2+2*c^2-b^2)/4=s*(s-b)+(a-c)^2/4 := by dsimp [s,semi]; ring
    unfold median q
    rw [he]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hmc : r≤median c a b := by
    have he : (2*a^2+2*b^2-c^2)/4=s*(s-c)+(a-b)^2/4 := by dsimp [s,semi]; ring
    unfold median r
    rw [he]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hl : s*(a+2*Real.sqrt ((s-b)*(s-c)))≤(p+q)*(p+r) := by
    nlinarith only [hp2,hqr,mul_nonneg (sub_nonneg.mpr hqp) (sub_nonneg.mpr hpr)]
  exact hl.trans (mul_le_mul (add_le_add hm₂ hmb) (add_le_add hm₂ hmc)
    (add_nonneg hp hr) (add_nonneg (by unfold m₂; positivity) (Real.sqrt_nonneg _)))
#print axioms lemma21
end LeanMathProofs.Range1201_1250.N1217
