import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
/- Jaksetic and Pecaric DOI10.7153/mia-18-90,
   Thm4 Eq(6), p1162. Finite positive measures, exact mass condition. -/
namespace LeanMathProofs.Range0651_0700.N0665
open MeasureTheory Set
theorem solution (μ : Measure ℝ) [IsFiniteMeasure μ] (a b c : ℝ)
    (hac : a≤c) (hcb : c≤b) (f g : ℝ→ℝ)
    (hf : AntitoneOn f (Icc a b))
    (hg : ∀ t∈Icc a b,0≤g t ∧ g t≤1)
    (hfi : IntegrableOn f (Icc a b) μ)
    (hgi : IntegrableOn g (Icc a b) μ)
    (hfg : IntegrableOn (fun t=>f t*g t) (Icc a b) μ)
    (hmass : μ.real (Ioc c b)=∫ t in Icc a b,g t ∂μ) :
    (∫ t in Ioc c b,f t ∂μ)≤∫ t in Icc a b,f t*g t ∂μ := by
  let ν := μ.restrict (Icc a b)
  let F := (Ioi c).indicator f
  let I := (Ioi c).indicator (fun _ : ℝ=> (1:ℝ))
  have hI : Integrable I ν := (integrable_const (1:ℝ)).indicator measurableSet_Ioi
  have hF : Integrable F ν := hfi.indicator measurableSet_Ioi
  have hL : Integrable (fun t=>F t+f c*g t) ν := hF.add (hgi.const_mul _)
  have hR : Integrable (fun t=>f t*g t+f c*I t) ν := hfg.add (hI.const_mul _)
  have H := integral_mono_ae hL hR (show ∀ᵐ t ∂ν,F t+f c*g t≤f t*g t+f c*I t from by
    filter_upwards [ae_restrict_mem (μ:=μ) measurableSet_Icc] with t ht
    have hc : c∈Icc a b := ⟨hac,hcb⟩
    by_cases h : c<t
    · have h1 := hf hc ht h.le
      have h2 := (hg t ht).2
      simp [F,I,h]
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
    · have h1 := hf ht hc (le_of_not_gt h)
      have h2 := (hg t ht).1
      simp [F,I,h]
      exact mul_le_mul_of_nonneg_right h1 h2)
  rw [integral_add hF (hgi.const_mul _),integral_add hfg (hI.const_mul _),
    integral_const_mul,integral_const_mul] at H
  have hset : Ioi c ∩ Icc a b = Ioc c b := by
    ext t
    constructor
    · rintro ⟨ht,hb⟩; exact ⟨ht,hb.2⟩
    · intro ht; exact ⟨ht.1,⟨hac.trans ht.1.le,ht.2⟩⟩
  have hE : (∫ t,F t ∂ν)=(∫ t in Ioc c b,f t ∂μ) := by
    unfold F ν
    rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,hset]
  have hE2 : (∫ t,I t ∂ν)=∫ t,g t ∂ν := by
    unfold I ν
    rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,hset]
    simp [setIntegral_const,hmass]
  rw [hE,hE2] at H
  linarith
#print axioms solution
end LeanMathProofs.Range0651_0700.N0665
