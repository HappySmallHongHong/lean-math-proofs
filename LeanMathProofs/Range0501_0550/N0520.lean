import Mathlib.Tactic
namespace LeanMathProofs.Range0501_0550.N0520
theorem solution (d : ℤ) :
    (∃ x y : ℤ, y=d*x+4∧y=2*d*x+2) ↔ d=1∨d=2∨d= -1∨d= -2 := by
  constructor
  · rintro ⟨x,y,h1,h2⟩
    have hp : d*x=2 := by linarith
    have hd : d∣(2:ℤ) := ⟨x,hp.symm⟩
    have hd0 : d≠0 := by intro h; simp [h] at hp
    have hx0 : x≠0 := by intro h; simp [h] at hp
    rcases lt_or_gt_of_ne hd0 with h|h <;> rcases lt_or_gt_of_ne hx0 with hx|hx
    · have hh := mul_le_mul_of_nonneg_left (show 1≤ -x by omega) (show 0≤ -d by omega)
      have he : -d≤2 := by nlinarith only [hh,hp]
      omega
    · have hh := mul_nonpos_of_nonpos_of_nonneg (show d≤0 by omega) (show 0≤x by omega)
      omega
    · have hh := mul_nonpos_of_nonneg_of_nonpos (show 0≤d by omega) (show x≤0 by omega)
      omega
    · have hh := mul_le_mul_of_nonneg_left (show 1≤x by omega) (show 0≤d by omega)
      have he : d≤2 := by nlinarith only [hh,hp]
      omega
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨2,6,by decide,by decide⟩
    · exact ⟨1,6,by decide,by decide⟩
    · exact ⟨-2,6,by decide,by decide⟩
    · exact ⟨-1,6,by decide,by decide⟩
#print axioms solution
end LeanMathProofs.Range0501_0550.N0520
