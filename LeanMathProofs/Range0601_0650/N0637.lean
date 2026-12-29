import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
/-! Finite-valued finite-state specialization of Cherny–Madan acceptability indices.
Frittelli lecture, https://ethz.ch/content/dam/ethz/special-interest/math/mathematical-research/fim-dam/Conferences/2012/delbaen_abstracts/Frittelli.pdf#page=10
with upper semicontinuity formulation from "Performance measurement with expectiles",
https://link.springer.com/article/10.1007/s10203-022-00369-8 (Definition 1).
In finite dimension closed upper level sets encode the Fatou behavior.
-/
namespace LeanMathProofs.Range0601_0650.N0637
structure CA (X : Type*) [TopologicalSpace X] [Add X] [SMul ℝ X] [LE X] where
  val : X → ℝ
  nonneg : ∀ x, 0 ≤ val x
  mono : ∀ x y, x ≤ y → val x ≤ val y
  scale : ∀ x (r : ℝ), 0 < r → val (r • x) = val x
  quasi : ∀ x y (t : ℝ), 0 ≤ t → t ≤ 1 → min (val x) (val y) ≤ val (t • x+(1-t) • y)
  fatou : ∀ t, IsClosed {x | t ≤ val x}

theorem acceptedAdd (C : CA (ℝ × ℝ)) {x y : ℝ × ℝ} {t : ℝ}
    (hx : t ≤ C.val x) (hy : t ≤ C.val y) : t ≤ C.val (x+y) := by
  have h := (le_min hx hy).trans (C.quasi x y (1/2) (by norm_num) (by norm_num))
  have heq : (2 : ℝ) • ((1/2 : ℝ) • x+(1-1/2 : ℝ) • y) = x+y := by
    ext <;> simp [smul_add,smul_smul] <;> ring
  rw [← C.scale _ 2 (by norm_num), heq] at h
  exact h

def good (x : ℝ × ℝ) : Prop := 0 ≤ x.1+x.2
noncomputable def index (x : ℝ × ℝ) : ℝ := by classical exact if good x then 1 else 0

noncomputable def model : CA (ℝ × ℝ) where
  val := index
  nonneg := by intro x; unfold index; split <;> norm_num
  mono := by
    intro x y h
    have hxy : good x → good y := by
      intro hx; unfold good at *
      exact le_trans hx (add_le_add h.1 h.2)
    unfold index
    split
    · rename_i hx; simp [hxy hx]
    · split <;> norm_num
  scale := by
    intro x r hr
    have h : good (r • x) ↔ good x := by
      unfold good; change 0 ≤ r*x.1+r*x.2 ↔ 0 ≤ x.1+x.2
      rw [← mul_add, mul_nonneg_iff_of_pos_left hr]
    unfold index; rw [h]
  quasi := by
    intro x y t ht ht1
    have h : good x → good y → good (t • x+(1-t) • y) := by
      intro hx hy
      unfold good at *
      change 0 ≤ t*x.1+(1-t)*y.1 + (t*x.2+(1-t)*y.2)
      nlinarith [mul_nonneg ht hx, mul_nonneg (show 0 ≤ 1-t by linarith) hy]
    unfold index
    split <;> split <;> simp_all <;> split <;> norm_num
  fatou := by
    intro t
    classical
    by_cases ht : t ≤ 0
    · have he : {x : ℝ × ℝ | t ≤ index x} = Set.univ := by
        ext x; simp only [Set.mem_setOf_eq,Set.mem_univ,iff_true]; unfold index; split <;> linarith
      rw [he]; exact isClosed_univ
    · by_cases ht1 : t ≤ 1
      · have he : {x : ℝ × ℝ | t ≤ index x} = {x | good x} := by
          ext x; simp only [Set.mem_setOf_eq]; unfold index; by_cases h : good x <;> simp [h,ht,ht1]
        rw [he]
        exact isClosed_le continuous_const (continuous_fst.add continuous_snd)
      · have he : {x : ℝ × ℝ | t ≤ index x} = ∅ := by
          ext x; simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]; unfold index; split <;> linarith
        rw [he]; exact isClosed_empty

theorem contrast : model.val (2,-1) = 1 ∧ model.val (1,-2) = 0 := by
  classical
  norm_num [model,index,good]
#print axioms acceptedAdd
#print axioms model
#print axioms contrast
end LeanMathProofs.Range0601_0650.N0637
