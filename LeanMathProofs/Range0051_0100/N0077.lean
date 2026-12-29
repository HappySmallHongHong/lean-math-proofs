import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

namespace LeanMathProofs.Range0051_0100.N0077

private def prod6 (n : ℕ) : ℕ := (n+1)*(n+2)*(n+3)*(n+4)*(n+5)*(n+6)

private theorem n_dvd_720 (n : ℕ) (h : n^3 ∣ prod6 n) : n ∣ 720 := by
  have hpow : n ∣ n^3 := ⟨n*n,by ring⟩
  have hn := dvd_trans hpow h
  have he : prod6 n = n*(n^5+21*n^4+175*n^3+735*n^2+1624*n+1764)+720 := by unfold prod6; ring
  rw [he] at hn
  exact (Nat.dvd_add_iff_right (show n ∣ n*(n^5+21*n^4+175*n^3+735*n^2+1624*n+1764) from ⟨_,rfl⟩)).mpr hn

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private theorem finite_certificate :
    ∀ i : Fin 721, 0<i.val → i.val^3 ∣ prod6 i.val →
      i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=6 ∨ i.val=12 := by decide

/-- Swiss MO Second Round 2026 N2. Algebraic reduction gives n|720; the remaining finite
certificate is checked by Lean's kernel by ordinary decide (not an external oracle).
Source: https://imosuisse.github.io/files/exams/second-round-2026-english.pdf -/
theorem swissMO2026_n2 (n : ℕ) (hn : 0<n) :
    n^3 ∣ (n+1)*(n+2)*(n+3)*(n+4)*(n+5)*(n+6) ↔
      n=1 ∨ n=2 ∨ n=3 ∨ n=6 ∨ n=12 := by
  constructor
  · intro h
    have hd : n ∣ 720 := n_dvd_720 n h
    have hle := Nat.le_of_dvd (by decide : 0 < 720) hd
    exact finite_certificate ⟨n,by omega⟩ hn h
  · rintro (rfl|rfl|rfl|rfl|rfl) <;> decide

#print axioms swissMO2026_n2
end LeanMathProofs.Range0051_0100.N0077
