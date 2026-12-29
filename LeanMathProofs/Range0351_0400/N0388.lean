import Mathlib.Tactic
namespace LeanMathProofs.Range0351_0400.N0388
theorem solution (n : ℤ) (hn : 0<n) :
    (∃ p j : ℤ, n≤p ∧ 3≤j ∧ p+3=n*(j-3) ∧ j+n=3*(p-n)) ↔
    n=1∨n=2∨n=3∨n=7 := by
  constructor
  · rintro ⟨p,j,hp,hj,h1,h2⟩
    have hfac : (3*n-1)*(3*j-13)=40 := by nlinarith
    have hn13 : n≤13 := by
      have hpos : 0<3*j-13 := by
        by_contra h
        have hh := mul_nonpos_of_nonneg_of_nonpos (show 0≤3*n-1 by omega) (show 3*j-13≤0 by omega)
        omega
      have hh := mul_le_mul_of_nonneg_left (show 1≤3*j-13 by omega) (show 0≤3*n-1 by omega)
      nlinarith only [hh,hfac]
    interval_cases n <;> norm_num at hfac h1 h2 ⊢ <;> omega
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨5,11,by decide,by decide,by decide,by decide⟩
    · exact ⟨5,7,by decide,by decide,by decide,by decide⟩
    · exact ⟨6,6,by decide,by decide,by decide,by decide⟩
    · exact ⟨11,5,by decide,by decide,by decide,by decide⟩
#print axioms solution
end LeanMathProofs.Range0351_0400.N0388
