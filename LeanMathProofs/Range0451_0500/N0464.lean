import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

namespace LeanMathProofs.Range0451_0500.N0464

theorem unique (n : ℕ) : Nat.lcm 36 n = Nat.gcd 36 n + 500 ↔ n=56 := by
  constructor
  · intro h
    have hg := Nat.gcd_mul_lcm 36 n
    have hd := Nat.gcd_dvd_left 36 n
    have hl := Nat.dvd_lcm_left 36 n
    rw [h] at hg hl
    have hpos : 0<Nat.gcd 36 n := Nat.gcd_pos_of_pos_left _ (by decide)
    have hle : Nat.gcd 36 n≤36 := Nat.le_of_dvd (by decide) hd
    have H : ∀ d : Fin 37, 0<d.val → d.val∣36 → 36∣d.val+500 → d.val=4 := by decide +kernel
    have hg4 : Nat.gcd 36 n=4 := H ⟨Nat.gcd 36 n, by omega⟩ hpos hd hl
    rw [hg4] at hg
    omega
  · rintro rfl; decide

#print axioms unique
end LeanMathProofs.Range0451_0500.N0464
