import Mathlib.Tactic
/- DOI 10.7153/mia-2024-27-32, Theorems 2–3, Eq.(9), pp.474–475. -/
namespace LeanMathProofs.Range0451_0500.N0451
theorem solution {f : ℝ→ℝ} {L a b : ℝ}
    (_hL : 0≤L) (hf : ∀ x≥0, ∀ y≥0, |f x-f y|≤L*|x-y|)
    (h0 : f 0=0) (ha : 0≤a) (hb : 0≤b) (hab : a+b≠0) :
    |f (a+b)-f a-f b| +
      abs (abs (a/(a+b)*f (a+b)-f a)-abs (b/(a+b)*f (a+b)-f b)) ≤ 4*L*a*b/(a+b) := by
  have hs : 0<a+b := lt_of_le_of_ne (add_nonneg ha hb) hab.symm
  let X := a/(a+b)*f (a+b)-f a
  let Y := b/(a+b)*f (a+b)-f b
  have hX : |X|≤2*L*a*b/(a+b) := by
    have h1 := hf (a+b) hs.le a ha
    have h2 := hf 0 le_rfl a ha
    rw [show a+b-a=b by ring,abs_of_nonneg hb] at h1
    rw [h0,show (0:ℝ)-a=-a by ring,abs_neg,abs_of_nonneg ha] at h2
    have hA : 0≤a/(a+b) := div_nonneg ha hs.le
    have hB : 0≤b/(a+b) := div_nonneg hb hs.le
    have hEq : X=a/(a+b)*(f (a+b)-f a)+b/(a+b)*(0-f a) := by
      dsimp [X]
      field_simp [hab]
      ring
    rw [hEq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hA,abs_of_nonneg hB]
    have h3 := mul_le_mul_of_nonneg_left h1 hA
    have h4 := mul_le_mul_of_nonneg_left h2 hB
    have he : a/(a+b)*(L*b)+b/(a+b)*(L*a)=2*L*a*b/(a+b) := by ring
    linarith
  have hY : |Y|≤2*L*a*b/(a+b) := by
    have h1 := hf (a+b) hs.le b hb
    have h2 := hf 0 le_rfl b hb
    rw [show a+b-b=a by ring,abs_of_nonneg ha] at h1
    rw [h0,show (0:ℝ)-b=-b by ring,abs_neg,abs_of_nonneg hb] at h2
    have hA : 0≤a/(a+b) := div_nonneg ha hs.le
    have hB : 0≤b/(a+b) := div_nonneg hb hs.le
    have hEq : Y=b/(a+b)*(f (a+b)-f b)+a/(a+b)*(0-f b) := by
      dsimp [Y]
      field_simp [hab]
      ring
    rw [hEq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hB,abs_of_nonneg hA]
    have h3 := mul_le_mul_of_nonneg_left h1 hB
    have h4 := mul_le_mul_of_nonneg_left h2 hA
    have he : b/(a+b)*(L*a)+a/(a+b)*(L*b)=2*L*a*b/(a+b) := by ring
    linarith
  have hXY : X+Y=f (a+b)-f a-f b := by dsimp [X,Y]; field_simp [hab]; ring
  have hR : 2*(2*L*a*b/(a+b))=4*L*a*b/(a+b) := by ring
  have htriangle := abs_add_le X Y
  change |f (a+b)-f a-f b|+abs (abs X-abs Y)≤4*L*a*b/(a+b)
  rw [← hXY,← hR]
  rcases le_total |X| |Y| with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith
#print axioms solution
end LeanMathProofs.Range0451_0500.N0451
