import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! CEMC Hypatia 2008 Q4(c). k terms 2 and 100-k terms -1.
There are k(k-1)/2 pairs of 2s, (100-k)(99-k)/2 pairs of -1s,
and k(100-k) mixed pairs. -/
namespace LeanMathProofs.Range1051_1100.N1074

def peizi (k : ℤ) : ℚ :=
  2*(k:ℚ)*(k-1)+((100:ℚ)-k)*(99-k)/2 - 2*(k:ℚ)*(100-k)

theorem square_factor (k : ℤ) :
    2*peizi k+198 = 9*((k:ℚ)-33)*(k-34) := by
  unfold peizi
  ring

theorem minimum (k : ℤ) :
    (-99:ℚ)≤peizi k ∧ (peizi k= -99 ↔ k=33 ∨ k=34) := by
  have hfac := square_factor k
  have hz : 0≤(k-33)*(k-34) := by
    by_cases h : k≤33
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hq : 0≤((k:ℚ)-33)*(k-34) := by exact_mod_cast hz
  constructor
  · nlinarith
  · constructor
    · intro hp
      have hzero : ((k:ℚ)-33)*(k-34)=0 := by nlinarith
      rcases mul_eq_zero.mp hzero with h|h
      · left
        have h' : (k:ℚ)=33 := by linarith
        exact_mod_cast h'
      · right
        have h' : (k:ℚ)=34 := by linarith
        exact_mod_cast h'
    · rintro (rfl|rfl) <;> norm_num [peizi]

#print axioms square_factor
#print axioms minimum
end LeanMathProofs.Range1051_1100.N1074
