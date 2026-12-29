import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
/- Chesneau–Pečarić, OMA10(1) (2026), Theorem4 §2.3,
 DOI 10.30538/psrp-oma2026.0188. Arbitrary integration measure; Lebesgue restricted
 to [a,b] and X(x)=x recover source. -/
namespace LeanMathProofs.Range1151_1200.N1177
open MeasureTheory Filter
variable {Ω : Type*} [MeasurableSpace Ω]
noncomputable def T (μ : Measure Ω) (w X : Ω → ℝ) (g : ℝ → ℝ) (n t : ℝ) :=
  ∫ x, w x ^ n * g (t*X x) ∂μ
theorem solution (μ : Measure Ω) (w X : Ω → ℝ) (g : ℝ → ℝ)
    (hw : Measurable w) (hX : Measurable X) (hg : Measurable g)
    (hw0 : ∀ᵐ x ∂μ, 0≤w x) (hX0 : ∀ᵐ x ∂μ, 0≤X x)
    (hg0 : ∀ x≥0, 0≤g x)
    (hlog : ∀ x≥0, ∀ y≥0, ∀ a b : ℝ, 0≤a → 0≤b → a+b=1 →
      g (a*x+b*y) ≤ g x ^ a * g y ^ b)
    (m n u v p q : ℝ) (hPQ : p.HolderConjugate q)
    (hm : 0<m) (hn : 0<n) (hu : 0<u) (hv : 0<v)
    (hA : Integrable (fun x => w x ^ (m*p)*g (u*X x)) μ)
    (hB : Integrable (fun x => w x ^ (n*q)*g (v*X x)) μ)
    (hC : Integrable (fun x => w x ^ (m+n)*g ((u/p+v/q)*X x)) μ) :
    T μ w X g (m+n) (u/p+v/q) ≤
    T μ w X g (m*p) u ^ (1/p) * T μ w X g (n*q) v ^ (1/q) := by
  let A := fun x => w x ^ m * g (u*X x) ^ (1/p)
  let B := fun x => w x ^ n * g (v*X x) ^ (1/q)
  have hAnon : 0 ≤ᵐ[μ] A := by
    filter_upwards [hw0,hX0] with x hx hz
    exact mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg (hg0 _ (mul_nonneg hu.le hz)) _)
  have hBnon : 0 ≤ᵐ[μ] B := by
    filter_upwards [hw0,hX0] with x hx hz
    exact mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg (hg0 _ (mul_nonneg hv.le hz)) _)
  have hp := hPQ.pos
  have hq := hPQ.symm.pos
  have hAeq : (fun x => A x ^ p) =ᵐ[μ] (fun x => w x ^ (m*p)*g (u*X x)) := by
    filter_upwards [hw0,hX0] with x hx hz
    have hgx := hg0 _ (mul_nonneg hu.le hz)
    dsimp [A]
    rw [Real.mul_rpow (Real.rpow_nonneg hx _) (Real.rpow_nonneg hgx _),← Real.rpow_mul hx,← Real.rpow_mul hgx]
    rw [div_mul_cancel₀ _ hp.ne',Real.rpow_one]
  have hBeq : (fun x => B x ^ q) =ᵐ[μ] (fun x => w x ^ (n*q)*g (v*X x)) := by
    filter_upwards [hw0,hX0] with x hx hz
    have hgx := hg0 _ (mul_nonneg hv.le hz)
    dsimp [B]
    rw [Real.mul_rpow (Real.rpow_nonneg hx _) (Real.rpow_nonneg hgx _),← Real.rpow_mul hx,← Real.rpow_mul hgx]
    rw [div_mul_cancel₀ _ hq.ne',Real.rpow_one]
  have hAm : Measurable A := by dsimp [A]; fun_prop
  have hBm : Measurable B := by dsimp [B]; fun_prop
  have hAp : MemLp A (ENNReal.ofReal p) μ := by
    apply (integrable_norm_rpow_iff hAm.aestronglyMeasurable (by simp [hp.not_le]) (by simp)).mp
    refine hA.congr ?_
    filter_upwards [hAeq,hAnon] with x hx hn
    simpa [Real.norm_of_nonneg hn,ENNReal.toReal_ofReal hp.le] using hx.symm
  have hBq : MemLp B (ENNReal.ofReal q) μ := by
    apply (integrable_norm_rpow_iff hBm.aestronglyMeasurable (by simp [hq.not_le]) (by simp)).mp
    refine hB.congr ?_
    filter_upwards [hBeq,hBnon] with x hx hn
    simpa [Real.norm_of_nonneg hn,ENNReal.toReal_ofReal hq.le] using hx.symm
  letI : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) := hPQ.ennrealOfReal
  have hAB : Integrable (fun x => A x * B x) μ := hAp.integrable_mul hBq
  have hpoint : (fun x => w x ^ (m+n)*g ((u/p+v/q)*X x)) ≤ᵐ[μ] (fun x => A x*B x) := by
    filter_upwards [hw0,hX0] with x hx hz
    have hsum : 1/p+1/q=1 := by simpa [one_div] using (Real.holderConjugate_iff.mp hPQ).2
    have hgc := hlog (u*X x) (mul_nonneg hu.le hz) (v*X x) (mul_nonneg hv.le hz)
      (1/p) (1/q) (by positivity) (by positivity) hsum
    have hh := mul_le_mul_of_nonneg_left hgc (Real.rpow_nonneg hx (m+n))
    dsimp [A,B]
    rw [show (u/p+v/q)*X x=(1/p)*(u*X x)+(1/q)*(v*X x) by ring, Real.rpow_add' hx (by positivity : 0<m+n).ne']
    rw [Real.rpow_add' hx (by positivity : 0<m+n).ne'] at hh
    convert hh using 1; ring
  unfold T
  refine (integral_mono_ae hC hAB hpoint).trans ?_
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg hPQ hAnon hBnon hAp hBq
  rw [integral_congr_ae hAeq,integral_congr_ae hBeq] at H
  exact H
end LeanMathProofs.Range1151_1200.N1177
#print axioms LeanMathProofs.Range1151_1200.N1177.solution
