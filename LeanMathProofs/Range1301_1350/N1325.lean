import Mathlib.Tactic

namespace LeanMathProofs.Range1301_1350.N1325
-- Komatsu, Integers 25 (2025), A106, Lemma 2, p.4, including stronger pairwise conclusion used in proof.
def star (n : ℤ) : ℤ := 6*n*(n-1)+1
theorem consecutive (n : ℤ) : Int.gcd (star n) (star (n+1)) = 1 := by
  have h1 : (Int.gcd (star n) (star (n+1)) : ℤ) ∣ star n := Int.gcd_dvd_left
  have h2 : (Int.gcd (star n) (star (n+1)) : ℤ) ∣ star (n+1) := Int.gcd_dvd_right
  have h3 := dvd_sub (dvd_mul_of_dvd_right h1 (n+1)) (dvd_mul_of_dvd_right h2 (n-1))
  have ee : (n+1)*star n-(n-1)*star (n+1) = 2 := by unfold star; ring
  rw [ee] at h3
  have h4 : Int.gcd (star n) (star (n+1)) ∣ 2 := by exact_mod_cast h3
  have hb := Nat.le_of_dvd (by decide : 0<2) h4
  have hn : Int.gcd (star n) (star (n+1)) ≠ 0 := by intro he; simp [he] at h4
  interval_cases hE : Int.gcd (star n) (star (n+1))
  · contradiction
  · rfl
  · norm_num at h1
    unfold star at h1
    have ee : 6*n*(n-1)+1 = 2*(3*n*(n-1))+1 := by ring
    rw [ee] at h1
    omega
theorem solution (n : ℤ) :
    Nat.gcd (Int.gcd (star n) (star (n+1))) ((star (n+2)).natAbs) = 1 := by
  rw [consecutive]; simp
#print axioms consecutive
#print axioms solution
end LeanMathProofs.Range1301_1350.N1325
