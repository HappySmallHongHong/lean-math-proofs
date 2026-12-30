import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Digits

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
/-! HMMT Feb 2026, Algebra and Number Theory Round Q2.
    Primary problem: https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/algnt/problems.pdf#page=1
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/algnt/solutions.pdf#page=1
    Original formalization of the mathematical target. -/
namespace LeanMathProofs.Range1701_1750.N1708

def hasSubstring (n : ℕ) : Prop := ∃ k : ℕ, n / 10^k % 10000 = 2026
theorem bounded_candidates (n : ℕ) (hn : n ≤ 420261) (hd : 101 ∣ n)
    (hs : hasSubstring n) : n=202606 ∨ n=420261 := by
  rcases hs with ⟨k,hk⟩
  have hkle : k≤2 := by
    by_contra! hk3
    have hp : 1000 ≤ 10^k := by
      change 10^3 ≤ 10^k
      exact Nat.pow_le_pow_right (by decide : 0<10) (show 3≤k by omega)
    have hdiv : n / 10^k ≥ 2026 := hk ▸ Nat.mod_le (n / 10^k) 10000
    have hpos : 0<10^k := Nat.pow_pos (by decide)
    have hm : n ≥ 2026*10^k := (Nat.le_div_iff_mul_le hpos).mp hdiv
    have hm2 := Nat.mul_le_mul_left 2026 hp
    omega
  rcases hd with ⟨m,hm⟩
  interval_cases k
  · norm_num at hk
    have hq : n/10000≤42 := by omega
    interval_cases (n/10000) <;> omega
  · norm_num at hk
    have hdv : n/10/10000=n/100000 := by rw [Nat.div_div_eq_div_mul]
    have hh := Nat.mod_add_div (n/10) 10000
    rw [hk,hdv] at hh
    have hq : n/100000≤4 := by omega
    interval_cases (n/100000) <;> omega
  · norm_num at hk
    have hdv : n/100/10000=n/1000000 := by rw [Nat.div_div_eq_div_mul]
    have hh := Nat.mod_add_div (n/100) 10000
    rw [hk,hdv] at hh
    have hq : n/1000000=0 := by omega
    omega
theorem two_smallest :
    101 ∣ 202606 ∧ hasSubstring 202606 ∧ 101 ∣ 420261 ∧ hasSubstring 420261 ∧
    (∀ n : ℕ, n<420261 → 101∣n → hasSubstring n → n=202606) := by
  refine ⟨by decide, ⟨2,by decide⟩, by decide, ⟨1,by decide⟩, ?_⟩
  intro n hn hd hs
  rcases bounded_candidates n hn.le hd hs with h|h
  · exact h
  · omega
#print axioms bounded_candidates
#print axioms two_smallest

end LeanMathProofs.Range1701_1750.N1708
