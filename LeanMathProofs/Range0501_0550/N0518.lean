import Mathlib.Data.Rat.Defs
import Mathlib.Tactic
namespace LeanMathProofs.Range0501_0550.N0518
-- Exactly seven ordered pairs, explicitly classified.
theorem solution (y z : ℕ) (hy : 0<y) (hz : 0<z) :
    (1:ℚ)/y-1/z=1/12 ↔
    (y=3∧z=4)∨(y=4∧z=6)∨(y=6∧z=12)∨(y=8∧z=24)∨
    (y=9∧z=36)∨(y=10∧z=60)∨(y=11∧z=132) := by
  constructor
  · intro h
    have hy0 : (y:ℚ)≠0 := by exact_mod_cast (ne_of_gt hy)
    have hz0 : (z:ℚ)≠0 := by exact_mod_cast (ne_of_gt hz)
    field_simp [hy0,hz0] at h
    have he : 12*z=12*y+y*z := by exact_mod_cast (show 12*(z:ℚ)=12*(y:ℚ)+(y:ℚ)*(z:ℚ) by linarith)
    have hy12 : y<12 := by
      by_contra hh
      have hm:=Nat.mul_le_mul_right z (show 12≤y by omega)
      omega
    interval_cases y <;> norm_num at he ⊢ <;> omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num
#print axioms solution
end LeanMathProofs.Range0501_0550.N0518
