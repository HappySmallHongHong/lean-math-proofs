import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic
/- Sayyari–Furuichi–Barsam, DOI 10.7153/jmi-2025-19-51,
   proof of Theorem 2.5(1), p.798: the final proof inequality sign is reversed.
   Reciprocal coordinates are used; the theorem's printed statement is correct. -/
namespace LeanMathProofs.Corrections.C0050
open Set Finset
open scoped BigOperators

/-- The correctly oriented intermediate bound, for arbitrary finite nonempty
    paired indices. Apply to g(v)=f(v⁻¹) and y_i=(x_i)⁻¹. -/
theorem corrected {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : ℝ → ℝ) (y : ι → ℝ) (σ : Equiv.Perm ι)
    (hσ : ∀ i, σ (σ i) = i) {l u t : ℝ}
    (hg : ConvexOn ℝ (Icc l u) g) (hy : ∀ i, y i ∈ Icc l u)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (∑ i, g ((y i + y (σ i)) / 2)) / (Fintype.card ι : ℝ) ≤
      (∑ i, g (t * y i + (1-t) * y (σ i))) / (Fintype.card ι : ℝ) := by
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  let q (i : ι) : ℝ := t * y i + (1-t) * y (σ i)
  have hq (i : ι) : q i ∈ Icc l u :=
    hg.1 (hy i) (hy (σ i)) ht.1 (sub_nonneg.mpr ht.2) (by ring)
  have point (i : ι) : g ((y i + y (σ i))/2) ≤
      (1/2 : ℝ)*g (q i) + (1/2 : ℝ)*g (q (σ i)) := by
    have h := hg.2 (hq i) (hq (σ i)) (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)+1/2=1)
    simp only [smul_eq_mul] at h
    have e : (1/2:ℝ)*q i + (1/2:ℝ)*q (σ i) = (y i + y (σ i))/2 := by
      dsimp [q]; rw [hσ]; ring
    rwa [e] at h
  have h := sum_le_sum (s := (univ : Finset ι)) (fun i _ => point i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, Equiv.sum_comp σ (fun i => g (q i))] at h
  have ht' : (∑ i, g ((y i + y (σ i))/2)) ≤ ∑ i, g (q i) := by linarith
  exact (div_le_div_iff_of_pos_right hn).mpr ht'

/-- f(z)=z⁻² on [1,2] is harmonically convex since g(v)=v²
    is convex in reciprocal coordinates on [1/2,1]. -/
noncomputable def f (z : ℝ) := z⁻¹ ^ 2

theorem reciprocal_convex : ConvexOn ℝ (Icc (1/2 : ℝ) 1) (fun x : ℝ => f x⁻¹) := by
  have h : ConvexOn ℝ (Icc (1/2 : ℝ) 1) (fun x : ℝ => x ^ 2) :=
    (convexOn_pow 2).subset (by intro x hx; exact (by norm_num : (0:ℝ) ≤ 1/2).trans hx.1) (convex_Icc _ _)
  simpa [f] using h

/-- n=2, x=(1,2), t=0. The erroneous reverse inequality says
    9/16 ≥ 5/8, which is false. -/
theorem printed_counterexample :
    (f 1 + f 2) / 2 > f (2 / ((1:ℝ)⁻¹ + (2:ℝ)⁻¹)) := by norm_num [f]

#print axioms corrected
#print axioms reciprocal_convex
#print axioms printed_counterexample
end LeanMathProofs.Corrections.C0050
