import Mathlib.Tactic
namespace LeanMathProofs.Range0301_0350.N0325
-- Volume of the drilled cube and its entire surface, including four tunnel walls.
def volume (s x : ℤ) := s^3-s*x^2
def surface (s x : ℤ) := 6*s^2-2*x^2+4*s*x
theorem solution (x : ℤ) :
    (0<x ∧ x<6 ∧ ∃ s : ℤ, 6<s ∧ volume s x=surface s x) ↔ x=5 := by
  constructor
  · rintro ⟨hx,hx',s,hs,he⟩
    unfold volume surface at he
    have hx5 : x≤5 := by omega
    have hsq : x^2≤25 := by nlinarith [mul_nonneg (show 0≤5-x by omega) (show 0≤5+x by omega)]
    have hs10 : s≤10 := by
      by_contra hh
      have hs11 : 11≤s := by omega
      have h1 : 10≤s^2-6*s-45 := by
        nlinarith [mul_nonneg (show 0≤s-11 by omega) (show 0≤s+5 by omega)]
      have h2 : 0≤45-x^2-4*x := by nlinarith
      have hh2 := mul_nonneg (show 0≤s by omega) h2
      have hh3 := mul_pos (show 0<s by omega) (show 0<s^2-6*s-45 by linarith)
      nlinarith [sq_nonneg x]
    interval_cases x <;> interval_cases s <;> norm_num at he ⊢
  · rintro rfl
    exact ⟨by decide,by decide,10,by decide,by decide⟩
#print axioms solution
end LeanMathProofs.Range0301_0350.N0325
