import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Fin

/-!
# Canadian Open Mathematics Challenge 2018, C1
Source: https://www2.cms.math.ca/Competitions/COMC/examarchive/comc2018-official-solutions-en.pdf#page=9

A pentagon-layer pyramid has 1, 5, 12, 22, ... cans in consecutive
layers. Its n-th layer is the n-th pentagonal number. Find the layer-15
count, count per layer when rearranged into 15 equal layers, and prove
that any such pyramid can be rearranged into a triangular prism with
the same number of layers.
-/

set_option autoImplicit false

namespace LeanMathProofs.Range0001_0050.N0011

/-- Pentagonal number, increasing by 3n+1 from layer n to n+1. -/
def pent : ℕ → ℕ
  | 0 => 0
  | n+1 => pent n + 3*n + 1

/-- A triangular layer of n cans on each side has this many cans. -/
def tri : ℕ → ℕ
  | 0 => 0
  | n+1 => tri n + n + 1

def pyramid (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, pent (i+1)

lemma pent_relation (n : ℕ) : pent (n+1) = tri (n+1) + n*(n+1) := by
  induction n with
  | zero => norm_num [pent, tri]
  | succ n ih =>
      change pent (n+1) + 3*(n+1) + 1 =
        (tri (n+1) + (n+1) + 1) + (n+1)*(n+1+1)
      rw [ih]
      ring

/-- The same-count identity for any height, including the boundary case zero. -/
theorem pyramid_eq (n : ℕ) : pyramid n = n * tri n := by
  induction n with
  | zero => norm_num [pyramid, tri]
  | succ n ih =>
      unfold pyramid
      rw [Finset.sum_range_succ]
      change pyramid n + pent (n+1) = (n+1)*tri (n+1)
      rw [ih, pent_relation]
      rw [show tri (n+1) = tri n + n + 1 from rfl]
      ring

theorem part_a : pent 15 = 330 := by decide

theorem part_b : pyramid 15 = 15 * 120 ∧ ∀ k, pyramid 15 = 15*k → k = 120 := by
  constructor
  · rw [pyramid_eq]
    decide
  · intro k hk
    have h : tri 15 = 120 := by decide
    rw [pyramid_eq, h] at hk
    omega

/-- Explicit existence of an equal-size rearrangement as a bijection of
    the original pentagonal slots and the new triangular prism slots. -/
theorem part_c (n : ℕ) (_hn : 2 ≤ n) :
    Nonempty ((Σ i : Fin n, Fin (pent (i.val+1))) ≃ (Fin n × Fin (tri n))) := by
  apply Nonempty.intro
  apply Fintype.equivOfCardEq
  simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_prod]
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => pent (i+1)) n).trans (pyramid_eq n)

#print axioms part_a
#print axioms part_b
#print axioms part_c

end LeanMathProofs.Range0001_0050.N0011
