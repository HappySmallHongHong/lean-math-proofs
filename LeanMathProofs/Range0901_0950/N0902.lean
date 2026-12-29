import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
/-! CEMC Hypatia 2016 Q4(b). Prices in integer dimes, EP fixed at 72;
LP's sales count is clipped to 0..100 and each pizza costs 50 dimes.
This clipping extends the source natural customer-count model to all
nonnegative prices without changing its maximizer. -/
namespace LeanMathProofs.Range0901_0950.N0902
def customers (p : ℤ) : ℤ := min 100 (max 0 (122-p))
def profit (p : ℤ) : ℤ := (p-50)*customers p
theorem maximum (p : ℤ) (hp : 0≤p) : profit p≤1296 := by
  unfold profit customers
  by_cases h : p≤22
  · rw [max_eq_right (by omega : (0:ℤ)≤122-p),min_eq_left (by omega : (100:ℤ)≤122-p)]
    nlinarith
  · by_cases h' : 122≤p
    · rw [max_eq_left (by omega : 122-p≤(0:ℤ)),min_eq_right (by decide : (0:ℤ)≤100)]
      simp
    · rw [max_eq_right (by omega : (0:ℤ)≤122-p),min_eq_right (by omega : 122-p≤100)]
      nlinarith [sq_nonneg (p-86)]

theorem answer (p : ℤ) (hp : 0≤p) : profit p=1296 ↔ p=86 := by
  constructor
  · intro he
    unfold profit customers at he
    by_cases h : p≤22
    · rw [max_eq_right (by omega : (0:ℤ)≤122-p),min_eq_left (by omega : (100:ℤ)≤122-p)] at he
      nlinarith
    · by_cases h' : 122≤p
      · rw [max_eq_left (by omega : 122-p≤(0:ℤ)),min_eq_right (by decide : (0:ℤ)≤100)] at he
        simp at he
      · rw [max_eq_right (by omega : (0:ℤ)≤122-p),min_eq_right (by omega : 122-p≤100)] at he
        have hsq : (p-86)*(p-86)=0 := by nlinarith
        rcases mul_eq_zero.mp hsq with hz|hz <;> omega
  · rintro rfl
    decide
#print axioms maximum
#print axioms answer
end LeanMathProofs.Range0901_0950.N0902
