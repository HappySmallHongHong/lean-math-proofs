import Mathlib

namespace LeanMathProofs.Range1551_1600.N1597

/-- Positive integer ratio units in the two bowls. -/
theorem lower (k l : ℕ) (hk : 0<k) (hl : 0<l) (h : 7*k+5*l=89) :
    36 ≤ 3*k+2*l := by omega

theorem witness : ∃ k l : ℕ, 0<k ∧ 0<l ∧ 7*k+5*l=89 ∧ 3*k+2*l=36 := by
  exact ⟨2,15,by decide⟩

theorem direct_counts (b1 r1 b2 r2 : ℕ)
    (hb1 : 0<b1) (_hr1 : 0<r1) (hb2 : 0<b2) (_hr2 : 0<r2)
    (h1 : 7*b1=3*r1) (h2 : 5*b2=2*r2) (hr : r1+r2=89) :
    36 ≤ b1+b2 := by
  let k:=r1/7
  let l:=r2/5
  have hk : r1=7*k ∧ b1=3*k := by dsimp [k]; omega
  have hl : r2=5*l ∧ b2=2*l := by dsimp [l]; omega
  have h := lower k l (by omega) (by omega) (by omega)
  omega

#print axioms direct_counts
#print axioms lower
#print axioms witness

end LeanMathProofs.Range1551_1600.N1597
