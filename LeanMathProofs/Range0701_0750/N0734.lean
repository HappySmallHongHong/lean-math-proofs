import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
/- Jurica Perić, J. Inequal. Appl. 2024:96, Theorem 3.2 Eq.(3.2)
   https://doi.org/10.1186/s13660-024-03178-2.
   Integral Lah–Ribarič refinement, both strong F-concavity and convexity.
   Source interval probability space generalized to arbitrary probability space.
   Integrability of the displayed composites is explicit. -/
namespace LeanMathProofs.Range0701_0750.N0734
open Set MeasureTheory
noncomputable def chord (f : ℝ→ℝ) (m M x:ℝ) :=
  (M-x)/(M-m)*f m+(x-m)/(M-m)*f M
private theorem pointwise (f:ℝ→ℝ) {m M : ℝ} (hm:m<M) (hf:ConvexOn ℝ (Icc m M) f) (x:ℝ) (hx:x∈Icc m M) :
    f x≤chord f m M x := by
  let u := (M-x)/(M-m)
  let v := (x-m)/(M-m)
  have hu : 0≤u := div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hm.le)
  have hv : 0≤v := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hm.le)
  have huv : u+v=1 := by dsimp [u,v]; field_simp [sub_ne_zero.mpr hm.ne']
  have e : u*m+v*M=x := by dsimp [u,v]; field_simp [sub_ne_zero.mpr hm.ne']; ring
  have H := hf.2 (show m∈Icc m M from ⟨le_rfl,hm.le⟩) (show M∈Icc m M from ⟨hm.le,le_rfl⟩) hu hv huv
  simp only [smul_eq_mul,e] at H
  exact H
private theorem integral_chord {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f:ℝ→ℝ) (g:Ω→ℝ) (m M:ℝ) (hg:Integrable g μ) :
    Integrable (fun x=>chord f m M (g x)) μ ∧
    (∫ x,chord f m M (g x) ∂μ)=chord f m M (∫ x,g x ∂μ) := by
  let c := (M*f m-m*f M)/(M-m)
  let k := (f M-f m)/(M-m)
  have e (t:ℝ) : chord f m M t=c+k*t := by unfold chord c k; ring
  have he : (fun x=>chord f m M (g x))=fun x=>c+k*g x := funext (fun x=>e (g x))
  rw [he,e]
  constructor
  · exact (integrable_const c).add (hg.const_mul k)
  · rw [integral_add (integrable_const _) (hg.const_mul _),integral_const,integral_const_mul]
    simp
private theorem upper {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f:ℝ→ℝ) (g:Ω→ℝ) (m M:ℝ) (hm:m<M) (hg:Integrable g μ)
    (hr:∀ᵐ x ∂μ,g x∈Icc m M) (hf:ConvexOn ℝ (Icc m M) f)
    (hfi:Integrable (fun x=>f (g x)) μ) :
    (∫ x,f (g x) ∂μ)≤chord f m M (∫ x,g x ∂μ) := by
  obtain ⟨hi,he⟩ := integral_chord μ f g m M hg
  rw [←he]
  exact integral_mono_ae hfi hi (hr.mono (fun x hx=>pointwise f hm hf _ hx))

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (f F:ℝ→ℝ) (g:Ω→ℝ) (m M:ℝ) (hm:m<M) (hg:Integrable g μ)
    (hr:∀ᵐ x ∂μ,g x∈Icc m M) (hc:ConvexOn ℝ (Icc m M) F)
    (hf:Integrable (fun x=>f (g x)) μ) (hF:Integrable (fun x=>F (g x)) μ) :
    let a := ∫ x,g x ∂μ
    let J := chord F m M a-(∫ x,F (g x) ∂μ)
    ((ConcaveOn ℝ (Icc m M) (fun x=>f x+F x)) →
      chord f m M a≤chord f m M a+J ∧ chord f m M a+J≤∫ x,f (g x) ∂μ) ∧
    ((ConvexOn ℝ (Icc m M) (fun x=>f x-F x)) →
      (∫ x,f (g x) ∂μ)≤chord f m M a-J ∧ chord f m M a-J≤chord f m M a) := by
  dsimp
  have H := upper μ F g m M hm hg hr hc hF
  constructor
  · intro h
    have H' := upper μ (fun x=> -(f x+F x)) g m M hm hg hr h.neg (hf.add hF).neg
    rw [integral_neg,integral_add hf hF] at H'
    unfold chord at *
    constructor <;> linarith
  · intro h
    have H' := upper μ (fun x=>f x-F x) g m M hm hg hr h (hf.sub hF)
    rw [integral_sub hf hF] at H'
    unfold chord at *
    constructor <;> linarith
#print axioms solution
end LeanMathProofs.Range0701_0750.N0734
