import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

namespace LeanMathProofs.Range0051_0100.N0078

/-- Swiss MO Second Round 2027 Junior N1 (archive N0), held 12 Dec 2026.
Source: https://imosuisse.github.io/files/exams/second-round-junior-2027-english.pdf -/
theorem swissMO2027_n0 (m n : ℕ) (hm : 0 < m) (_hn : 0 < n) :
    m*n=2026*m+Nat.gcd m n ↔ n=2027 ∧ (m=1 ∨ m=2027) := by
  constructor
  · intro h
    have hgpos := Nat.gcd_pos_of_pos_left n hm
    have hgmax := Nat.gcd_le_left n hm
    have hlo : 2026 < n := by
      by_contra! hle
      have hx := Nat.mul_le_mul_left m hle
      nlinarith
    have hhi : n < 2028 := by
      by_contra! hge
      have hx := Nat.mul_le_mul_left m hge
      nlinarith
    have hn' : n=2027 := by omega
    subst n
    have hgm : Nat.gcd m 2027 = m := by nlinarith
    have hd : m ∣ 2027 := Nat.gcd_eq_left_iff_dvd.mp hgm
    exact ⟨rfl, (Nat.dvd_prime (by norm_num : Nat.Prime 2027)).mp hd⟩
  · rintro ⟨rfl, rfl | rfl⟩ <;> norm_num

#print axioms swissMO2027_n0
end LeanMathProofs.Range0051_0100.N0078
