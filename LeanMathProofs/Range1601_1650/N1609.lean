import Mathlib

namespace LeanMathProofs.Range1601_1650.N1609

/- Ceresuela et al., EJGTA14(2) (2026), Eq. (7), Moore-bound finite
geometric matrix sum. Encode the two coordinates of M^i(0,1) and
M^i(r,2-r) with M=[[r-1,r],[z,z]]. The scalar identity is exact and does
not require graph realization or a spectral assertion. -/

open Finset
def iteratePair (r z : ℝ) (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a,b)
  | n+1 => let v := iteratePair r z a b n
           ((r-1)*v.1+r*v.2, z*v.1+z*v.2)

private theorem increments (r z : ℝ) (n : ℕ) :
    let v := iteratePair r z r (2-r) n
    let w := iteratePair r z r (2-r) (n+1)
    let u := iteratePair r z 0 1 n
    w.1-v.1 = (r+2*z-2)*u.1 ∧ w.2-v.2 = (r+2*z-2)*u.2 := by
  induction n with
  | zero => simp [iteratePair]; ring_nf; constructor <;> ring
  | succ n ih =>
    dsimp only at ih ⊢
    simp only [iteratePair] at ⊢
    rcases ih with ⟨h1,h2⟩
    simp only [iteratePair] at h1 h2
    constructor <;> nlinarith [congrArg (fun x : ℝ => (r-1)*x) h1,
      congrArg (fun x : ℝ => r*x) h2, congrArg (fun x : ℝ => z*x) h1,
      congrArg (fun x : ℝ => z*x) h2]

theorem finite_sum (r z : ℝ) (k : ℕ) :
    (r+2*z-2) * (∑ i ∈ range (k+1),
      ((iteratePair r z 0 1 i).1+(iteratePair r z 0 1 i).2)) =
    (iteratePair r z r (2-r) (k+1)).1+
      (iteratePair r z r (2-r) (k+1)).2-2 := by
  induction k with
  | zero => simp [iteratePair, sum_range_succ]; ring
  | succ k ih =>
    rw [show k+1+1 = (k+1)+1 by rfl, sum_range_succ, mul_add, ih]
    rcases increments r z (k+1) with ⟨h1,h2⟩
    linarith [h1,h2]

theorem closed_bound (r z : ℝ) (k : ℕ) (h : r+2*z-2 ≠ 0) :
    (∑ i ∈ range (k+1),
      ((iteratePair r z 0 1 i).1+(iteratePair r z 0 1 i).2)) =
    ((iteratePair r z r (2-r) (k+1)).1+
      (iteratePair r z r (2-r) (k+1)).2-2)/(r+2*z-2) := by
  apply (eq_div_iff h).2
  rw [mul_comm]
  exact finite_sum r z k

#print axioms finite_sum
#print axioms closed_bound
end LeanMathProofs.Range1601_1650.N1609
