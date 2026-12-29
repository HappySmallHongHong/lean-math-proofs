import Mathlib.Tactic
import Mathlib.Data.Nat.Digits
/-! CMS COMC 2025 C1, official pp.13–14 (PDF p.14).
https://cms.math.ca/wp-content/uploads/2026/03/COMC2025-official-solutions-final.pdf#page=14 -/
namespace LeanMathProofs.Range0951_1000.N0995
theorem part_a : Nat.ofDigits 5 [0,0,1,1,3]=2025 ∧
    Nat.digits 5 2025=[0,0,1,1,3] := by
  constructor
  · decide
  · have h := Nat.digits_ofDigits 5 (by decide) [0,0,1,1,3] (by decide) (by decide)
    change Nat.digits 5 2025 = [0,0,1,1,3] at h
    exact h
theorem part_b (x : ℝ) :
    x^2-(Nat.ofDigits 16 [0,2]:ℝ)*x+(Nat.ofDigits 16 [15,10]:ℝ)=0 ↔
    x=(Nat.ofDigits 16 [7]:ℝ) ∨ x=(Nat.ofDigits 16 [9,1]:ℝ) := by
  norm_num [Nat.ofDigits]

  constructor
  · intro h
    have h' : (x-7)*(x-25)=0 := by nlinarith
    rcases mul_eq_zero.mp h' with h|h
    · left; linarith
    · right; linarith
  · rintro (rfl|rfl) <;> norm_num
theorem part_c (n : ℕ) (hn : 5≤n) :
    Nat.ofDigits n [4,2] ∣ Nat.ofDigits n [0,0,0,2] ↔ n=6 := by
  have h1 : Nat.ofDigits n [4,2]=4+n*2 := by simp [Nat.ofDigits]
  have h2 : Nat.ofDigits n [0,0,0,2]=n*(n*(n*2)) := by simp [Nat.ofDigits]
  rw [h1,h2]
  constructor
  · have hp : 4+n*2=2*(n+2) := by ring
    have hq : n*(n*(n*2))=2*n^3 := by ring
    rw [hp,hq,Nat.mul_dvd_mul_iff_left (by decide : 0<2)]
    intro hd
    have hdi : ((n:ℤ)+2) ∣ (n:ℤ)^3 := by exact_mod_cast hd
    have h : ((n:ℤ)+2) ∣ (8:ℤ) := by
      have hh : ((n:ℤ)+2) ∣ ((n:ℤ)+2)*((n:ℤ)^2-2*n+4) := dvd_mul_right _ _
      have hh' := dvd_sub hh hdi
      convert hh' using 1; ring
    have hnat : n+2 ∣ 8 := by exact_mod_cast h
    have hb := Nat.le_of_dvd (by decide : 0<8) hnat
    have hc : n≤6 := by omega
    interval_cases n <;> norm_num at *
  · rintro rfl; decide
#print axioms part_a
#print axioms part_b
#print axioms part_c
end LeanMathProofs.Range0951_1000.N0995
