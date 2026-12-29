import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic
/- DOI 10.7153/mia-2025-28-02, Theorem 1 (16),(17), pp.26–27.
   Right derivatives allow nonsmooth convex functions as in the source. -/
namespace LeanMathProofs.Range0401_0450.N0422
open Set Finset
open scoped BigOperators
noncomputable def rd (f : ℝ → ℝ) (x : ℝ) := derivWithin f (Ioi x) x
noncomputable def B (f : ℝ → ℝ) (y z : ℝ) := f y-f z-rd f z*(y-z)

private theorem support {S : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ S f)
    {x y : ℝ} (hx : x ∈ interior S) (hy : y ∈ interior S) : 0 ≤ B f y x := by
  unfold B rd
  rcases lt_trichotomy x y with h|rfl|h
  · have h1 := hf.rightDeriv_le_slope_of_mem_interior hx (interior_subset hy) h
    rw [slope_def_field] at h1
    have h2 := (le_div_iff₀ (sub_pos.mpr h)).mp h1
    linarith
  · simp
  · have h1 := hf.slope_le_leftDeriv_of_mem_interior (interior_subset hy) hx h
    have h2 := hf.leftDeriv_le_rightDeriv_of_mem_interior hx
    have h3 := h1.trans h2
    rw [slope_def_field] at h3
    have h4 := (div_le_iff₀ (sub_pos.mpr h)).mp h3
    linarith

private theorem lowerB {S : Set ℝ} {f g : ℝ → ℝ} {m y z : ℝ}
    (hg : ConvexOn ℝ S g) (hfg : ConvexOn ℝ S (fun t => f t-m*g t))
    (hy : y ∈ interior S) (hz : z ∈ interior S) :
    m*B g y z ≤ B f y z := by
  have d1 := hg.hasDerivWithinAt_rightDeriv_of_mem_interior hz
  have d2 := hfg.hasDerivWithinAt_rightDeriv_of_mem_interior hz
  have d3 : HasDerivWithinAt f ((rd (fun t => f t-m*g t) z)+m*rd g z) (Ioi z) z := by
    convert d2.add (d1.const_mul m) using 1
    ext t
    ring
  have hr := d3.derivWithin (uniqueDiffWithinAt_Ioi z)
  have h := support hfg hz hy
  unfold B at h ⊢
  change rd f z = _ at hr
  rw [hr]
  dsimp at h
  linarith

private theorem upperB {S : Set ℝ} {f g : ℝ → ℝ} {M y z : ℝ}
    (hg : ConvexOn ℝ S g) (hfg : ConvexOn ℝ S (fun t => M*g t-f t))
    (hy : y ∈ interior S) (hz : z ∈ interior S) :
    B f y z ≤ M*B g y z := by
  have d1 := hg.hasDerivWithinAt_rightDeriv_of_mem_interior hz
  have d2 := hfg.hasDerivWithinAt_rightDeriv_of_mem_interior hz
  have d3 : HasDerivWithinAt f (M*rd g z-rd (fun t => M*g t-f t) z) (Ioi z) z := by
    convert (d1.const_mul M).sub d2 using 1
    ext t
    ring
  have hr := d3.derivWithin (uniqueDiffWithinAt_Ioi z)
  have h := support hfg hz hy
  unfold B at h ⊢
  change rd f z = _ at hr
  rw [hr]
  dsimp at h
  linarith

private theorem sum_forward {ι : Type*} [Fintype ι] (w x : ι → ℝ)
    (hws : ∑ i, w i = 1) (f : ℝ → ℝ) (d : ℝ) :
    (∑ i, w i * B f (x i) d) =
      (∑ i, w i*f (x i))-f d-rd f d*((∑ i, w i*x i)-d) := by
  unfold B
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have h : (∑ i, w i * (rd f d * x i)) = rd f d * ∑ i, w i*x i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [h, ← sum_mul, hws, one_mul, ← sum_mul, hws, one_mul]

private theorem sum_reverse {ι : Type*} [Fintype ι] (w x : ι → ℝ)
    (hws : ∑ i, w i = 1) (f : ℝ → ℝ) (e : ℝ) :
    (∑ i, w i * B f e (x i)) =
      f e-(∑ i, w i*f (x i))-(∑ i, w i*rd f (x i)*(e-x i)) := by
  unfold B
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc]
  rw [← sum_mul, hws, one_mul]

theorem lower {ι : Type*} [Fintype ι] {S : Set ℝ} {f g : ℝ → ℝ} {m d e : ℝ}
    (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i = 1)
    (hx : ∀ i, x i ∈ interior S) (hd : d ∈ interior S) (he : e ∈ interior S)
    (hg : ConvexOn ℝ S g) (hfg : ConvexOn ℝ S (fun t => f t-m*g t)) :
    f d+rd f d*((∑ i, w i*x i)-d)+m*((∑ i, w i*g (x i))-g d-rd g d*((∑ i, w i*x i)-d))
        ≤ ∑ i, w i*f (x i) ∧
    (∑ i, w i*f (x i)) ≤ f e-(∑ i, w i*rd f (x i)*(e-x i))-
      m*(g e-(∑ i, w i*g (x i))-(∑ i, w i*rd g (x i)*(e-x i))) := by
  have h1 := sum_le_sum (s := (univ : Finset ι)) (fun i _ =>
    mul_le_mul_of_nonneg_left (lowerB hg hfg (hx i) hd) (hw i))
  have h2 := sum_le_sum (s := (univ : Finset ι)) (fun i _ =>
    mul_le_mul_of_nonneg_left (lowerB hg hfg he (hx i)) (hw i))
  have pull (c : ℝ) (p : ι → ℝ) :
      (∑ i, w i*(c*p i)) = c*(∑ i, w i*p i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [pull, sum_forward w x hws, sum_forward w x hws] at h1
  rw [pull, sum_reverse w x hws, sum_reverse w x hws] at h2
  constructor <;> linarith

theorem upper {ι : Type*} [Fintype ι] {S : Set ℝ} {f g : ℝ → ℝ} {M d e : ℝ}
    (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i = 1)
    (hx : ∀ i, x i ∈ interior S) (hd : d ∈ interior S) (he : e ∈ interior S)
    (hg : ConvexOn ℝ S g) (hfg : ConvexOn ℝ S (fun t => M*g t-f t)) :
    f e-(∑ i, w i*rd f (x i)*(e-x i))-
      M*(g e-(∑ i, w i*g (x i))-(∑ i, w i*rd g (x i)*(e-x i))) ≤
        (∑ i, w i*f (x i)) ∧
    (∑ i, w i*f (x i)) ≤
      f d+rd f d*((∑ i, w i*x i)-d)+M*((∑ i, w i*g (x i))-g d-rd g d*((∑ i, w i*x i)-d)) := by
  have h1 := sum_le_sum (s := (univ : Finset ι)) (fun i _ =>
    mul_le_mul_of_nonneg_left (upperB hg hfg (hx i) hd) (hw i))
  have h2 := sum_le_sum (s := (univ : Finset ι)) (fun i _ =>
    mul_le_mul_of_nonneg_left (upperB hg hfg he (hx i)) (hw i))
  have pull (c : ℝ) (p : ι → ℝ) :
      (∑ i, w i*(c*p i)) = c*(∑ i, w i*p i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [pull, sum_forward w x hws, sum_forward w x hws] at h1
  rw [pull, sum_reverse w x hws, sum_reverse w x hws] at h2
  constructor <;> linarith

#print axioms lower
#print axioms upper
end LeanMathProofs.Range0401_0450.N0422
