import Mathlib.Tactic
namespace LeanMathProofs.Range0301_0350.N0333
theorem solution (m n : ℤ) (hm : 0<m) (_hn : 0<n) :
    n^2-6*n=m^2+m-10 ↔ m=1 ∧ (n=2 ∨ n=4) := by
  constructor
  · intro h
    have hfac : (2*m+1-(2*n-6))*(2*m+1+(2*n-6))=5 := by nlinarith
    let u:=2*m+1-(2*n-6)
    let v:=2*m+1+(2*n-6)
    have huv : u*v=5 := hfac
    have hsum : u+v=4*m+2 := by dsimp [u,v]; ring
    have hu : 0<u := by
      by_contra hh
      have hv : 0<v := by omega
      have hbad := mul_nonpos_of_nonpos_of_nonneg (show u≤0 by omega) (show 0≤v by omega)
      omega
    have hv : 0<v := by
      by_contra hh
      have hbad := mul_nonpos_of_nonneg_of_nonpos (show 0≤u by omega) (show v≤0 by omega)
      omega
    have hu5 : u≤5 := by
      have h := mul_le_mul_of_nonneg_right (show 1≤v by omega) (show 0≤u by omega)
      nlinarith only [h,huv]
    have hv5 : v≤5 := by
      have h := mul_le_mul_of_nonneg_right (show 1≤u by omega) (show 0≤v by omega)
      nlinarith only [h,huv]
    have hdiff : v-u=4*n-12 := by dsimp [u,v]; ring
    interval_cases u <;> interval_cases v <;> norm_num at huv <;> omega
  · rintro ⟨rfl,rfl|rfl⟩ <;> norm_num
#print axioms solution
end LeanMathProofs.Range0301_0350.N0333
