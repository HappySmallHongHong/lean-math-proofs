import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Ring.Abs

namespace LeanMathProofs.Range0001_0050.N0046

private theorem no_square (a z : ℤ) (ha : 0 ≤ a)
    (hl : a^2 < z) (hu : z < (a+1)^2) : ¬ ∃ m : ℤ, m^2 = z := by
  rintro ⟨m, hm⟩
  let t := |m|
  have ht : 0 ≤ t := abs_nonneg _
  have ht2 : t^2 = z := by
    dsimp [t]
    rw [sq_abs, hm]
  by_cases h : t ≤ a
  · have h1 := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a+t by omega)
    nlinarith
  · have h1 := mul_nonneg (show 0 ≤ t-(a+1) by omega) (show 0 ≤ t+(a+1) by omega)
    nlinarith

def P (n : ℤ) : ℤ := n^4+4*n^3+22*n^2+36*n+18

theorem solution (n : ℤ) (hn : 0<n) : (∃ m : ℤ, m^2 = P n) ↔ n=1 := by
  constructor
  · intro hex
    by_cases h1 : n=1
    · exact h1
    exfalso
    by_cases h2 : n=2
    · subst n
      exact no_square 15 (P 2) (by norm_num) (by norm_num [P]) (by norm_num [P]) hex
    by_cases h3 : n=3
    · subst n
      exact no_square 22 (P 3) (by norm_num) (by norm_num [P]) (by norm_num [P]) hex
    have h4 : 4 ≤ n := by omega
    have hid : P n = (n^2+2*n+9)^2-63 := by unfold P; ring
    have hs : 16 ≤ n^2 := by nlinarith [mul_nonneg (show 0 ≤ n-4 by omega) (show 0 ≤ n+4 by omega)]
    apply no_square (n^2+2*n+8) (P n) _ _ _ hex
    · nlinarith
    · rw [hid]; nlinarith
    · rw [hid]; ring_nf; omega
  · rintro rfl
    exact ⟨9, by norm_num [P]⟩
end LeanMathProofs.Range0001_0050.N0046
#print axioms LeanMathProofs.Range0001_0050.N0046.solution
