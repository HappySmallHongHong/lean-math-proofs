import Mathlib.Tactic

namespace LeanMathProofs.Range1351_1400.N1383
/-! UKMT Maclaurin2025 Q5. Positive m,n with m dividing n+20 and n dividing m+25.
Official problem: https://ukmt.org.uk/wp-content/uploads/2025/03/Maclaurin_2025_Paper.pdf#page=3 -/
theorem bound (m n : ℕ) (hm : 0<m) (hn : 0<n)
    (h1 : m ∣ n+20) (h2 : n ∣ m+25) : m+n≤115 := by
  obtain ⟨p,hp⟩ := h1
  obtain ⟨q,hq⟩ := h2
  have hp0 : 0<p := by
    by_cases hh : p=0
    · rw [hh,Nat.mul_zero] at hp
      omega
    · omega
  have hq0 : 0<q := by
    by_cases hh : q=0
    · rw [hh,Nat.mul_zero] at hq
      omega
    · omega
  by_cases hp1 : p=1
  · subst p
    rw [Nat.mul_one] at hp
    have hq2 : 2≤q := by
      by_cases hh : q=1
      · rw [hh,Nat.mul_one] at hq
        omega
      · omega
    have hh := Nat.mul_le_mul_left n hq2
    omega
  by_cases hq1 : q=1
  · subst q
    rw [Nat.mul_one] at hq
    have hp2 : 2≤p := by omega
    have hh := Nat.mul_le_mul_left m hp2
    omega
  have hp2 : 2≤p := by omega
  have hq2 : 2≤q := by omega
  have hpm := Nat.mul_le_mul_left m hp2
  have hqn := Nat.mul_le_mul_left n hq2
  omega
theorem attained : 0<(45:ℕ) ∧ 0<(70:ℕ) ∧ 45∣70+20 ∧ 70∣45+25 ∧ 45+70=115 := by decide
#print axioms bound
#print axioms attained
end LeanMathProofs.Range1351_1400.N1383
