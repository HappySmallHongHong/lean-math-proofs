import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Cast.Basic

/-!
# CJMO 2026, J3: a coprime lattice-triangle sum

Source: https://cms.math.ca/wp-content/uploads/2026/04/CJMO2026-solutions.pdf#page=1
See page 3, question J3. Mathematical restatement:
For coprime integers a,b ≥ 2, sum (a−2x)(b−2y) over the integral points strictly
within the triangle with vertices (0,0), (a,0), (0,b). The answer is zero.

The interior is expressed by x,y ≥ 1 and bx+ay<ab. An enclosing rectangular
grid has total weight zero by reflection in the vertical midline. Central
reflection exchanges the triangle with its complementary half and preserves
the weight; the coprimality condition excludes lattice points on the diagonal.
-/
open Finset
namespace LeanMathProofs.Range0001_0050.N0009

abbrev Point := ℕ × ℕ

def rect (a b : ℕ) : Finset Point := (Icc 1 (a-1)).product (Icc 1 (b-1))

def below (a b : ℕ) : Finset Point :=
  (rect a b).filter (fun p => b*p.1 + a*p.2 < a*b)

def above (a b : ℕ) : Finset Point :=
  (rect a b).filter (fun p => a*b < b*p.1 + a*p.2)

def weight (a b : ℕ) (p : Point) : ℤ :=
  ((a : ℤ) - 2*(p.1 : ℤ)) * ((b : ℤ) - 2*(p.2 : ℤ))

def reflectX (a : ℕ) (p : Point) : Point := (a-p.1,p.2)
def reflectXY (a b : ℕ) (p : Point) : Point := (a-p.1,b-p.2)

lemma mem_rect_iff {a b : ℕ} {p : Point} :
    p ∈ rect a b ↔ 1 ≤ p.1 ∧ p.1 < a ∧ 1 ≤ p.2 ∧ p.2 < b := by
  simp only [rect, product_eq_sprod, mem_product, mem_Icc]
  omega

lemma rx_mem {a b : ℕ} {p : Point} (h : p ∈ rect a b) :
    reflectX a p ∈ rect a b := by
  rcases mem_rect_iff.mp h with ⟨hx0,hx1,hy0,hy1⟩
  apply mem_rect_iff.mpr
  simp only [reflectX]
  omega

lemma rxy_mem {a b : ℕ} {p : Point} (h : p ∈ rect a b) :
    reflectXY a b p ∈ rect a b := by
  rcases mem_rect_iff.mp h with ⟨hx0,hx1,hy0,hy1⟩
  apply mem_rect_iff.mpr
  simp only [reflectXY]
  omega

lemma rx_involution {a b : ℕ} {p : Point} (h : p ∈ rect a b) :
    reflectX a (reflectX a p) = p := by
  rcases mem_rect_iff.mp h with ⟨hx0,hx1,hy0,hy1⟩
  apply Prod.ext
  · simp only [reflectX]
    omega
  · rfl

lemma rxy_involution {a b : ℕ} {p : Point} (h : p ∈ rect a b) :
    reflectXY a b (reflectXY a b p) = p := by
  rcases mem_rect_iff.mp h with ⟨hx0,hx1,hy0,hy1⟩
  apply Prod.ext <;> simp only [reflectXY] <;> omega

lemma rx_weight {a b : ℕ} {p : Point} (h : p ∈ rect a b) :
    weight a b (reflectX a p) = -weight a b p := by
  rcases mem_rect_iff.mp h with ⟨hx0,hx1,hy0,hy1⟩
  simp only [weight, reflectX, Nat.cast_sub (Nat.le_of_lt hx1)]
  ring

lemma rxy_weight {a b : ℕ} {p : Point} (h : p ∈ rect a b) :
    weight a b (reflectXY a b p) = weight a b p := by
  rcases mem_rect_iff.mp h with ⟨hx0,hx1,hy0,hy1⟩
  simp only [weight, reflectXY, Nat.cast_sub (Nat.le_of_lt hx1),
    Nat.cast_sub (Nat.le_of_lt hy1)]
  ring

lemma rect_weight_zero (a b : ℕ) : ∑ p ∈ rect a b, weight a b p = 0 := by
  have h : ∑ p ∈ rect a b, weight a b p = ∑ p ∈ rect a b, -weight a b p := by
    refine sum_bij' (fun p _ => reflectX a p) (fun p _ => reflectX a p)
      (fun p hp => rx_mem hp) (fun p hp => rx_mem hp)
      (fun p hp => rx_involution hp) (fun p hp => rx_involution hp) ?_
    intro p hp
    rw [rx_weight hp, neg_neg]
  rw [sum_neg_distrib] at h
  omega

lemma no_diag {a b : ℕ} (hcop : Nat.Coprime a b) {p : Point}
    (hp : p ∈ rect a b) : b*p.1 + a*p.2 ≠ a*b := by
  intro he
  rcases mem_rect_iff.mp hp with ⟨hx0,hx1,hy0,hy1⟩
  have hdiv : b ∣ a * p.2 := by
    refine ⟨a-p.1, ?_⟩
    rw [Nat.mul_sub_left_distrib, mul_comm b a]
    omega
  have hydiv : b ∣ p.2 := hcop.symm.dvd_of_dvd_mul_left hdiv
  have hle : b ≤ p.2 := Nat.le_of_dvd (by omega) hydiv
  omega

lemma reflect_lin {a b : ℕ} {p : Point} (hp : p ∈ rect a b) :
    (b*(reflectXY a b p).1 + a*(reflectXY a b p).2) +
        (b*p.1 + a*p.2) = 2*(a*b) := by
  rcases mem_rect_iff.mp hp with ⟨hx0,hx1,hy0,hy1⟩
  have hx : b*(a-p.1) + b*p.1 = a*b := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hx1), mul_comm]
  have hy : a*(b-p.2) + a*p.2 = a*b := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hy1)]
  simp only [reflectXY]
  omega

lemma below_to_above {a b : ℕ} {p : Point} (hp : p ∈ below a b) :
    reflectXY a b p ∈ above a b := by
  obtain ⟨hr,hl⟩ := mem_filter.mp hp
  have he := reflect_lin hr
  apply mem_filter.mpr
  exact ⟨rxy_mem hr, by omega⟩

lemma above_to_below {a b : ℕ} {p : Point} (hp : p ∈ above a b) :
    reflectXY a b p ∈ below a b := by
  obtain ⟨hr,hl⟩ := mem_filter.mp hp
  have he := reflect_lin hr
  apply mem_filter.mpr
  exact ⟨rxy_mem hr, by omega⟩

lemma sums_equal (a b : ℕ) :
    ∑ p ∈ below a b, weight a b p = ∑ p ∈ above a b, weight a b p := by
  refine sum_bij' (fun p _ => reflectXY a b p) (fun p _ => reflectXY a b p)
    (fun p hp => below_to_above hp) (fun p hp => above_to_below hp)
    (fun p hp => rxy_involution (mem_filter.mp hp).1)
    (fun p hp => rxy_involution (mem_filter.mp hp).1) ?_
  intro p hp
  exact (rxy_weight (mem_filter.mp hp).1).symm

lemma rect_partition (a b : ℕ) (hcop : Nat.Coprime a b) :
    below a b ∪ above a b = rect a b := by
  ext p
  simp only [mem_union, below, above, mem_filter]
  constructor
  · rintro (⟨hr,_⟩|⟨hr,_⟩) <;> exact hr
  · intro hr
    have hn := no_diag hcop hr
    by_cases hl : b*p.1 + a*p.2 < a*b
    · exact Or.inl ⟨hr,hl⟩
    · exact Or.inr ⟨hr, by omega⟩

lemma partition_disjoint (a b : ℕ) : Disjoint (below a b) (above a b) := by
  apply disjoint_left.mpr
  intro p hp hq
  have h1 := (mem_filter.mp hp).2
  have h2 := (mem_filter.mp hq).2
  omega

theorem solution (a b : ℕ) (_ha : 2 ≤ a) (_hb : 2 ≤ b) (hcop : Nat.Coprime a b) :
    ∑ p ∈ below a b, weight a b p = 0 := by
  have hzero := rect_weight_zero a b
  rw [← rect_partition a b hcop, sum_union (partition_disjoint a b)] at hzero
  have he := sums_equal a b
  omega

#print axioms solution
end LeanMathProofs.Range0001_0050.N0009
