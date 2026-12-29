import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Canadian Senior Mathematics Contest 2025, B3
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2025CSMC.html

The complement of a real sequence b starts with c₁=1 and satisfies
cₙ = b₁cₙ₋₁ + ⋯ + bₙ₋₁c₁. Here we use indexing from zero:
b 0 means b₁ in the source, and similarly for c.

(a) When bₙ = 2^(n-1), evaluate c₂,c₃,c₄.
(b) A geometric b has a complement satisfying cₙ = t cₙ₋₁ for n≥3.
(c) For an arithmetic b, if c₂₀₂₅=3, c₂₀₂₆=0, c₂₀₂₇=-3,
    c₂₀₂₈=3, determine b₂₀₂₅.
-/

set_option autoImplicit false

namespace LeanMathProofs.Range0001_0050.N0012

def Complement (b c : ℕ → ℝ) : Prop :=
  c 0 = 1 ∧ ∀ n, c (n+1) = ∑ i ∈ Finset.range (n+1), b (n-i) * c i


/-- Reversing the finite summation recovers the source's order of indexing. -/
theorem complement_equiv (b c : ℕ → ℝ) :
    Complement b c ↔
      (c 0 = 1 ∧ ∀ n, c (n+1) =
        ∑ i ∈ Finset.range (n+1), b i * c (n-i)) := by
  have heq (n : ℕ) :
      (∑ i ∈ Finset.range (n+1), b (n-i)*c i) =
      (∑ i ∈ Finset.range (n+1), b i*c (n-i)) := by
    calc
      _ = ∑ i ∈ Finset.range (n+1), b (n+1-1-i) * c (n-(n+1-1-i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hil := Finset.mem_range.mp hi
        rw [show n+1-1-i = n-i by omega, show n-(n-i) = i by omega]
      _ = _ := Finset.sum_range_reflect (fun i => b i*c (n-i)) (n+1)
  constructor
  · intro hc
    exact ⟨hc.1, fun n => (hc.2 n).trans (heq n)⟩
  · intro hc
    exact ⟨hc.1, fun n => (hc.2 n).trans (heq n).symm⟩

theorem part_a (b c : ℕ → ℝ) (hc : Complement b c)
    (hb : ∀ n, b n = (2:ℝ)^n) :
    c 1 = 1 ∧ c 2 = 3 ∧ c 3 = 9 := by
  have h1 : c 1 = 1 := by
    rw [hc.2 0]
    norm_num [Finset.sum_range_succ, hb, hc.1]
  have h2 : c 2 = 3 := by
    rw [hc.2 1]
    norm_num [Finset.sum_range_succ, hb, hc.1, h1]
  have h3 : c 3 = 9 := by
    rw [hc.2 2]
    norm_num [Finset.sum_range_succ, hb, hc.1, h1, h2]
  exact ⟨h1,h2,h3⟩

/-- In fact the conclusion holds even when the ratio is zero. -/
theorem geometric_recurrence (b c : ℕ → ℝ) (hc : Complement b c)
    (r : ℝ) (hb : ∀ n, b (n+1) = r*b n) (n : ℕ) :
    c (n+2) = (b 0+r)*c (n+1) := by
  calc
    c (n+2) = ∑ i ∈ Finset.range (n+2), b (n+1-i)*c i := hc.2 (n+1)
    _ = (∑ i ∈ Finset.range (n+1), b (n+1-i)*c i) + b 0*c (n+1) := by
      rw [Finset.sum_range_succ]
      simp
    _ = r*(∑ i ∈ Finset.range (n+1), b (n-i)*c i) + b 0*c (n+1) := by
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have hil := Finset.mem_range.mp hi
      rw [show n+1-i = (n-i)+1 by omega, hb]
      ring
    _ = (b 0+r)*c (n+1) := by rw [← hc.2 n]; ring

theorem part_b (b c : ℕ → ℝ) (hc : Complement b c)
    (hg : ∃ r : ℝ, r ≠ 0 ∧ ∀ n, b (n+1) = r*b n) :
    ∃ t : ℝ, ∀ n : ℕ, 2 ≤ n → c n = t*c (n-1) := by
  obtain ⟨r,_,hr⟩ := hg
  refine ⟨b 0+r, ?_⟩
  intro n hn
  rw [show n = (n-2)+2 by omega]
  have h := geometric_recurrence b c hc r hr (n-2)
  rw [show (n-2)+2-1 = (n-2)+1 by omega]
  exact h

/-- An arithmetic b yields a second-order linear recurrence. -/
theorem arithmetic_recurrence (b c : ℕ → ℝ) (hc : Complement b c)
    (d : ℝ) (hb : ∀ n, b (n+1) = b n+d) (n : ℕ) :
    c (n+3)-2*c (n+2)+c (n+1) =
      b 0*c (n+2)+(b 1-2*b 0)*c (n+1) := by
  have h1 : c (n+3) =
      (∑ i ∈ Finset.range (n+1), b (n+2-i)*c i) +
      b 1*c (n+1)+b 0*c (n+2) := by
    rw [hc.2 (n+2), Finset.sum_range_succ, Finset.sum_range_succ]
    rw [show n+2-(n+1) = 1 by omega]
    simp
  have h2 : c (n+2) =
      (∑ i ∈ Finset.range (n+1), b (n+1-i)*c i) +
      b 0*c (n+1) := by
    rw [hc.2 (n+1), Finset.sum_range_succ]
    simp
  have h3 := hc.2 n
  have hs : (∑ i ∈ Finset.range (n+1), b (n+2-i)*c i) =
      2*(∑ i ∈ Finset.range (n+1), b (n+1-i)*c i) -
      (∑ i ∈ Finset.range (n+1), b (n-i)*c i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hil := Finset.mem_range.mp hi
    rw [show n+2-i = ((n-i)+1)+1 by omega,
      show n+1-i = (n-i)+1 by omega, hb (n-i+1), hb (n-i)]
    ring
  linear_combination h1 - 2*h2 + h3 + hs

lemma arithmetic_formula (b : ℕ → ℝ) (d : ℝ)
    (hb : ∀ n, b (n+1) = b n + d) (n : ℕ) :
    b n = b 0 + (n : ℝ)*d := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [hb n, ih]
      push_cast
      ring

theorem part_c (b c : ℕ → ℝ) (hc : Complement b c)
    (ha : ∃ d : ℝ, ∀ n, b (n+1) = b n+d)
    (h25 : c 2024 = 3) (h26 : c 2025 = 0)
    (h27 : c 2026 = -3) (h28 : c 2027 = 3) :
    b 2024 = -6075 := by
  obtain ⟨d,hd⟩ := ha
  have h1 := arithmetic_recurrence b c hc d hd 2024
  have h2 := arithmetic_recurrence b c hc d hd 2023
  norm_num [h25,h26,h27,h28] at h1 h2
  have h0 : b 0 = -3 := by linarith
  have hb1 : b 1 = -6 := by linarith
  have hdiff : d = -3 := by
    have hd0 := hd 0
    norm_num at hd0
    linarith
  rw [arithmetic_formula b d hd, h0, hdiff]
  norm_num

#print axioms complement_equiv
#print axioms part_a
#print axioms part_b
#print axioms part_c

end LeanMathProofs.Range0001_0050.N0012
