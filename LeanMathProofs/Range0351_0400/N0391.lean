import Mathlib.Data.Rat.Defs
import Mathlib.Tactic
namespace LeanMathProofs.Range0351_0400.N0391
-- These positive integral solutions are unbounded in their first coordinate.
-- Consequently there are infinitely many distinct pairs.
private theorem grow (k : ℕ) :
    ∃ m n : ℤ, k<m ∧ 1<m ∧ m<n ∧ m^2+n^2+m+n=3*m*n := by
  induction k with
  | zero => exact ⟨2,3,by decide,by decide,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨m,n,hm,hm1,hmn,he⟩:=ih
    refine ⟨n,3*n-m-1,by omega,by omega,by omega,?_⟩
    linear_combination he
theorem solution (bound : ℕ) :
    ∃ m n : ℕ, bound<m ∧ 0<m ∧ m<n ∧
      ((m:ℚ)+1)/n+((n:ℚ)+1)/m=3 := by
  obtain ⟨m,n,hm,hm1,hmn,h⟩:=grow bound
  let a:=m.toNat
  let b:=n.toNat
  have ha : (a:ℤ)=m := by dsimp [a]; omega
  have hb : (b:ℤ)=n := by dsimp [b]; omega
  have he : (a:ℚ)^2+(b:ℚ)^2+(a:ℚ)+(b:ℚ)=3*(a:ℚ)*(b:ℚ) := by
    exact_mod_cast (show (a:ℤ)^2+(b:ℤ)^2+(a:ℤ)+(b:ℤ)=3*(a:ℤ)*(b:ℤ) by rw [ha,hb]; exact h)
  refine ⟨a,b,by omega,by omega,by omega,?_⟩
  have ha0 : (a:ℚ)≠0 := by exact_mod_cast (show a≠0 by omega)
  have hb0 : (b:ℚ)≠0 := by exact_mod_cast (show b≠0 by omega)
  field_simp [ha0,hb0]
  nlinarith only [he]
#print axioms solution
end LeanMathProofs.Range0351_0400.N0391
