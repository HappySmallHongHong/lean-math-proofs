import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! CMS COMC 2022 C1, official solutions p.8.
https://cms.math.ca/wp-content/uploads/2023/01/COMC2022-official-solutions-en.pdf#page=8 -/
namespace LeanMathProofs.Range0901_0950.N0934
def rootOf (a b x : ℝ) : Prop := x^2+a*x+b=0
theorem no_roots (a b : ℝ) : (¬ ∃ x, rootOf a b x) ↔ a^2<4*b := by
  constructor
  · intro h
    by_contra hn
    have hd : 0≤a^2-4*b := by linarith
    have hs := Real.sq_sqrt hd
    apply h
    refine ⟨(-a+Real.sqrt (a^2-4*b))/2,?_⟩
    unfold rootOf
    nlinarith
  · intro h
    rintro ⟨x,hx⟩
    unfold rootOf at hx
    nlinarith [sq_nonneg (2*x+a)]
theorem two_roots (a b : ℝ) : (∃ x y, x≠y ∧ rootOf a b x ∧ rootOf a b y) ↔ 4*b<a^2 := by
  constructor
  · rintro ⟨x,y,hne,hx,hy⟩
    unfold rootOf at hx hy
    have hprod : (x-y)*(x+y+a)=0 := by nlinarith
    have hsum : x+y+a=0 := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne)
    have hsq := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    nlinarith
  · intro h
    have hd : 0<a^2-4*b := by linarith
    have hs := Real.sq_sqrt hd.le
    have hp := Real.sqrt_pos.2 hd
    refine ⟨(-a+Real.sqrt (a^2-4*b))/2,(-a-Real.sqrt (a^2-4*b))/2,by linarith,?_,?_⟩ <;>
      unfold rootOf <;> nlinarith
theorem part_a (a : ℤ) :
    (¬ ∃ x, rootOf (a:ℝ) 1 x) ↔ a=-1 ∨ a=0 ∨ a=1 := by
  rw [no_roots]
  have he : (a:ℝ)^2 < 4*(1:ℝ) ↔ a^2<4 := by exact_mod_cast Iff.rfl
  rw [he]
  constructor
  · intro h
    have ha : -2<a := by nlinarith
    have hb : a<2 := by nlinarith
    omega
  · rintro (rfl|rfl|rfl) <;> decide
theorem part_b (a b : ℤ) :
    ((¬ ∃ x, rootOf (a:ℝ) (b:ℝ) x) ∧ (¬ ∃ x, rootOf (b:ℝ) (a:ℝ) x)) ↔
      (a=1 ∧ b=1) ∨ (a=2 ∧ b=2) ∨ (a=3 ∧ b=3) := by
  rw [no_roots,no_roots]
  constructor
  · rintro ⟨h1,h2⟩
    have hi : a^2 < 4*b := by exact_mod_cast h1
    have hj : b^2 < 4*a := by exact_mod_cast h2
    have ha : 0<a := by nlinarith
    have hb : 0<b := by nlinarith
    have hmul : a^2*b^2 < (4*b)*(4*a) := mul_lt_mul'' hi hj (sq_nonneg _) (sq_nonneg _)
    have hprod : a*b < 16 := by
      by_contra! h
      have hc := mul_nonneg (show 0≤a*b by positivity) (show 0≤a*b-16 by omega)
      nlinarith
    have hs : a<4 ∨ b<4 := by
      by_contra! h
      have hh := mul_le_mul h.1 h.2 (by decide : (0:ℤ)≤4) ha.le
      omega
    have ha' : a<4 := by rcases hs with h|h <;> first | exact h | nlinarith
    have hb' : b<4 := by nlinarith
    interval_cases a <;> interval_cases b <;> norm_num at *
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num
def goodPairs : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 8).product (Finset.Icc 1 8)).filter
      (fun p => 4*p.2 < p.1^2 ∧ 4*p.1 < p.2^2)
theorem part_c_membership (a b : ℕ) :
    (a,b) ∈ goodPairs ↔ 1≤a ∧ a≤8 ∧ 1≤b ∧ b≤8 ∧
    (∃ x y, x≠y ∧ rootOf (a:ℝ) (b:ℝ) x ∧ rootOf (a:ℝ) (b:ℝ) y) ∧
    (∃ x y, x≠y ∧ rootOf (b:ℝ) (a:ℝ) x ∧ rootOf (b:ℝ) (a:ℝ) y) := by
  rw [two_roots,two_roots]
  simp [goodPairs]
  norm_cast
  tauto
theorem part_c : goodPairs.card=12 := by decide
#print axioms part_a
#print axioms part_b
#print axioms part_c_membership
#print axioms part_c
end LeanMathProofs.Range0901_0950.N0934
