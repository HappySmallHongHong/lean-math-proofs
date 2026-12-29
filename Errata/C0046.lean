import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic

/- Y. Ren, M. A. Ighachane, M. Sababheh,
   MIA 28 (2025), 587–607, DOI 10.7153/mia-2025-28-36.
   Independent counterexamples and corrected finite weighted conclusions for
   Theorem 5 Eq. (13), p.592, and Theorem 8 Eq. (20), p.595.
   Coordinates are the image interval under Ψ, with f replaced by f ∘ Ψ⁻¹. -/
namespace LeanMathProofs.Corrections.C0046
open Finset Set
open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι]

def avg (w x : ι → ℝ) : ℝ := ∑ i, w i * x i

private theorem mean_mem (l h : ℝ) (w x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hx : ∀ i, x i ∈ Icc l h) :
    avg w x ∈ Icc l h := by
  simpa only [avg, smul_eq_mul] using
    (convex_Icc l h).sum_mem (t := univ) (w := w) (z := x)
      (fun i _ => hw i) hs (fun i _ => hx i)

private theorem midpoint_le {l h : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc l h) f) {u v : ℝ}
    (hu : u ∈ Icc l h) (hv : v ∈ Icc l h) :
    f ((u+v)/2) ≤ (f u + f v)/2 := by
  have ha : 0 ≤ (1:ℝ)/2 := by norm_num
  have hh := hf.2 hu hv ha ha (by norm_num : (1:ℝ)/2 + 1/2 = 1)
  simp only [smul_eq_mul] at hh
  convert hh using 1 <;> ring_nf

private theorem weighted_midpoint {l h : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc l h) f) (w x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hx : ∀ i, x i ∈ Icc l h) {z : ℝ} (hz : z ∈ Icc l h) :
    2 * avg w (fun i => f ((z+x i)/2)) ≤ avg w (fun i => f (x i)) + f z := by
  have H : (∑ i, w i * f ((z+x i)/2)) ≤
      ∑ i, w i * ((f z + f (x i))/2) := by
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (midpoint_le hf hz (hx i)) (hw i)
  have EQ : (∑ i, w i * ((f z + f (x i))/2)) =
      (f z + ∑ i, w i * f (x i))/2 := by
    calc
      _ = ∑ i, (w i * f z + w i * f (x i))/2 := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [← sum_div, sum_add_distrib, ← sum_mul, hs, one_mul]
  rw [EQ] at H
  unfold avg
  linarith

theorem corrected_eq13 {l h : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc l h) f) (w x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hx : ∀ i, x i ∈ Icc l h) :
    let z := avg w x
    let A := avg w (fun i => f (x i))
    let M := avg w (fun i => f ((z+x i)/2))
    A - 2*(A-M) ≤ f z := by
  dsimp
  have hmid := weighted_midpoint hf w x hw hs hx (mean_mem l h w x hw hs hx)
  linarith

theorem corrected_eq13_concave {l h : ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Icc l h) f) (w x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hx : ∀ i, x i ∈ Icc l h) :
    let z := avg w x
    let A := avg w (fun i => f (x i))
    let M := avg w (fun i => f ((z+x i)/2))
    f z ≤ A - 2*(A-M) := by
  have H := corrected_eq13 hf.neg w x hw hs hx
  dsimp at H ⊢
  simp only [avg, Pi.neg_apply, mul_neg, sum_neg_distrib] at H ⊢
  linarith

private theorem mercer_pair {l h : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc l h) f) {u : ℝ} (hu : u ∈ Icc l h) :
    f u + f (l+h-u) ≤ f l + f h := by
  have hlh : l ≤ h := hu.1.trans hu.2
  by_cases he : l = h
  · have hu' : u = l := le_antisymm (he ▸ hu.2) hu.1
    subst h
    subst u
    have E : l+l-l = l := by ring
    rw [E]
  · have hp : 0 < h-l := sub_pos.mpr (lt_of_le_of_ne hlh he)
    let a : ℝ := (h-u)/(h-l)
    let b : ℝ := (u-l)/(h-l)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hu.2) hp.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hu.1) hp.le
    have hab : a+b=1 := by dsimp [a,b]; field_simp
    have hu1 : a*l+b*h=u := by dsimp [a,b]; field_simp; ring
    have hu2 : b*l+a*h=l+h-u := by dsimp [a,b]; field_simp; ring
    have hl : l ∈ Icc l h := ⟨le_rfl,hlh⟩
    have hh : h ∈ Icc l h := ⟨hlh,le_rfl⟩
    have H1 := hf.2 hl hh ha hb hab
    have H2 := hf.2 hl hh hb ha (by linarith)
    simp only [smul_eq_mul] at H1 H2
    rw [hu1] at H1
    rw [hu2] at H2
    calc
      _ ≤ (a*f l+b*f h)+(b*f l+a*f h) := add_le_add H1 H2
      _ = (a+b)*f l+(a+b)*f h := by ring
      _ = _ := by rw [hab,one_mul,one_mul]

theorem corrected_eq20 {l h : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc l h) f) (w x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hx : ∀ i, x i ∈ Icc l h) :
    let z := avg w x
    let C := f l + f h - avg w (fun i => f (x i))
    let M := avg w (fun i => f (l+h-(z+x i)/2))
    C - f (l+h-z) ≤ 2*(C-M) := by
  dsimp
  let z := avg w x
  let r : ι → ℝ := fun i => l+h-x i
  have hz := mean_mem l h w x hw hs hx
  have hR : l+h-z ∈ Icc l h := by
    constructor <;> dsimp [z] <;> linarith [hz.1,hz.2]
  have hr : ∀ i, r i ∈ Icc l h := by
    intro i
    constructor <;> dsimp [r] <;> linarith [(hx i).1,(hx i).2]
  have Hmid := weighted_midpoint hf w r hw hs hr hR
  have HEQ : (fun i => f ((l+h-z+r i)/2)) =
      (fun i => f (l+h-(z+x i)/2)) := by
    funext i
    congr 1
    dsimp [r]
    ring
  rw [HEQ] at Hmid
  have Hsum : (∑ i, w i * (f (x i) + f (r i))) ≤
      ∑ i, w i * (f l + f h) := by
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (mercer_pair hf (hx i)) (hw i)
  simp only [mul_add, sum_add_distrib, ← sum_mul, hs, one_mul] at Hsum
  change f l + f h - avg w (fun i => f (x i)) - f (l+h-z) ≤
    2*(f l + f h - avg w (fun i => f (x i)) -
      avg w (fun i => f (l+h-(z+x i)/2)))
  have Hsum' : avg w (fun i => f (x i)) + avg w (fun i => f (r i)) ≤ f l + f h := by
    simpa [avg] using Hsum
  linarith [Hmid,Hsum']

private def w2 : Fin 2 → ℝ := fun _ => 1/2
private def x2 : Fin 2 → ℝ := ![0,2]

theorem eq13_counterexample :
    ConvexOn ℝ (Icc (0:ℝ) 2) (fun x => x^2) ∧
    (∀ i, 0 < w2 i) ∧ (∑ i, w2 i = 1) ∧
    (∀ i, x2 i ∈ Icc (0:ℝ) 2) ∧
    let z := avg w2 x2
    let A := avg w2 (fun i => (x2 i)^2)
    let M := avg w2 (fun i => ((z+x2 i)/2)^2)
    ¬ A + 2*(A-M) ≤ z^2 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (convexOn_pow 2).subset (fun _ h => h.1) (convex_Icc _ _)
  · intro i; norm_num [w2]
  · norm_num [w2, Fin.sum_univ_two]
  · intro i; fin_cases i <;> norm_num [x2]
  · norm_num [avg,w2,x2,Fin.sum_univ_two]

theorem eq20_counterexample :
    ConvexOn ℝ (Icc (0:ℝ) 2) (fun _ => (1:ℝ)) ∧
    (∀ i, 0 < w2 i) ∧ (∑ i, w2 i = 1) ∧
    (∀ i, x2 i ∈ Icc (0:ℝ) 2) ∧
    let f : ℝ → ℝ := fun _ => 1
    let z := avg w2 x2
    let C := f 0 + f 2 - avg w2 (fun i => f (x2 i))
    let M := avg w2 (fun i => f (0+2-(z+x2 i)/2))
    ¬ C - f (0+2-z) ≤ 2*(C-2*M) := by
  refine ⟨convexOn_const 1 (convex_Icc _ _),?_,?_,?_,?_⟩
  · intro i; norm_num [w2]
  · norm_num [w2,Fin.sum_univ_two]
  · intro i; fin_cases i <;> norm_num [x2]
  · norm_num [avg,w2,x2,Fin.sum_univ_two]

#print axioms corrected_eq13
#print axioms corrected_eq13_concave
#print axioms corrected_eq20
#print axioms eq13_counterexample
#print axioms eq20_counterexample
end
end LeanMathProofs.Corrections.C0046
