import Mathlib.Tactic
namespace LeanMathProofs.Range1301_1350.N1326
-- Komatsu, Integers 25 (2025), A106, proof Theorem 1, Eqs. (3)-(4), p.6.
theorem solution (n y z : ℤ) (hn : 6 ≤ n)
    (hy : |y| ≤ 2*n) (hz : |z| ≤ 3*n) (h : n*y+(2*n+1)*z = 6*n^2-6*n+1) :
    y=2*n-10 ∧ z=2*n+1 := by
  have hy' := abs_le.mp hy
  have hz' := abs_le.mp hz
  let q := -(y-(2*n-10))-2*(z-(2*n+1))
  have eqz : z-(2*n+1)=n*q := by dsimp [q]; nlinarith
  have eqy' : n*(y-(2*n-10)+(2*n+1)*q)=0 := by nlinarith [eqz, congrArg (fun x : ℤ => (2*n+1)*x) eqz]
  have eqy := (mul_eq_zero.mp eqy').resolve_left (by omega)
  have hq : q=0 := by
    by_contra h'
    rcases lt_or_gt_of_ne h' with hneg|hpos
    · have hmul := mul_nonneg (show 0≤2*n+1 by omega) (show 0≤ -q-1 by omega)
      nlinarith
    · have hmul := mul_nonneg (show 0≤n by omega) (show 0≤q-1 by omega)
      nlinarith
  rw [hq] at eqy eqz
  constructor <;> omega
#print axioms solution
end LeanMathProofs.Range1301_1350.N1326
