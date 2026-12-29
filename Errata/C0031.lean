import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
/- Jaksetic and Pecaric DOI10.7153/mia-18-90,
   Thm5 Eq(9), p1162. Repair reversed interval; finite positive measures. -/
namespace LeanMathProofs.Corrections.C0031
open MeasureTheory Set
theorem corrected (μ : Measure ℝ) [IsFiniteMeasure μ] (a b c : ℝ)
    (hac : a≤c) (hcb : c≤b) (f g : ℝ→ℝ)
    (hf : AntitoneOn f (Icc a b))
    (hfn : ∀ t∈Icc a b, 0 ≤ f t)
    (hg : ∀ t∈Icc a b,0≤g t ∧ g t≤1)
    (hfi : IntegrableOn f (Icc a b) μ)
    (hgi : IntegrableOn g (Icc a b) μ)
    (hfg : IntegrableOn (fun t=>f t*g t) (Icc a b) μ)
    (hmass : μ.real (Ioc c b)≤∫ t in Icc a b,g t ∂μ) :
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
  have hE2 : (∫ t,I t ∂ν)=μ.real (Ioc c b) := by
    unfold I ν
    rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,hset]
    simp [setIntegral_const]
  rw [hE,hE2] at H
  have hc0 := hfn c ⟨hac,hcb⟩
  have hm := mul_le_mul_of_nonneg_left hmass hc0
  change f c * μ.real (Ioc c b) ≤ f c * (∫ t,g t ∂ν) at hm
  linarith

/-- The printed interval is empty; the corrected target integral is 1. -/
theorem printed_counterexample :
    let μ : Measure ℝ := Measure.dirac 1
    μ.real (Ioc 1 0) ≤ (∫ _ in Icc 0 1, (0:ℝ) ∂μ) ∧
      ¬ ((∫ _ in Ioc 0 1, (1:ℝ) ∂μ) ≤ (∫ _ in Icc 0 1, (0:ℝ) ∂μ)) := by
  dsimp
  have he : Ioc (1:ℝ) 0 = ∅ := by
    ext t
    simp only [mem_Ioc,mem_empty_iff_false,iff_false]
    intro h
    linarith [h.1,h.2]
  have h1 : (Measure.dirac (1:ℝ)).real (Ioc 0 1) = 1 := by
    rw [measureReal_def, Measure.dirac_apply_of_mem]
    · norm_num
    · simp
  rw [he]
  simp [setIntegral_const,h1]

theorem full_counterexample :
    let μ : Measure ℝ := Measure.dirac 1
    let f : ℝ → ℝ := fun _ => 1
    let g : ℝ → ℝ := fun _ => 0
    AntitoneOn f (Icc 0 1) ∧
    (∀ t ∈ Icc 0 1, 0 ≤ f t ∧ 0 ≤ g t ∧ g t ≤ 1) ∧
    IntegrableOn f (Icc 0 1) μ ∧ IntegrableOn g (Icc 0 1) μ ∧
    IntegrableOn (fun t => f t * g t) (Icc 0 1) μ ∧
    μ.real (Ioc 1 0) ≤ ∫ t in Icc 0 1,g t ∂μ ∧
      ¬ ((∫ t in Ioc 0 1,f t ∂μ) ≤ (∫ t in Icc 0 1,f t*g t ∂μ)) := by
  dsimp
  refine ⟨by intro x _ y _ _; rfl, by norm_num, ?_, ?_, ?_, ?_⟩
  · exact (integrable_const (1:ℝ)).integrableOn
  · exact (integrable_const (0:ℝ)).integrableOn
  · simp
  · simpa using printed_counterexample

#print axioms corrected
#print axioms full_counterexample
#print axioms printed_counterexample
end LeanMathProofs.Corrections.C0031
