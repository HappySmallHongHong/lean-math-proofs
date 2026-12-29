import Mathlib

/- CMS CLMC2024 Q11. Iterating rational f(x)=−4/(x+2) from 2024, period three gives nearest integer −2 at step 2024.
   Exact rational orbit; defined_orbit excludes 0 and −2, avoiding totalized division ambiguity. Official general formula needs x≠0 as well as x≠−2. -/

namespace LeanMathProofs.Range1651_1700.N1658
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def f (x : ℚ) : ℚ := -4/(x+2)
def iter : ℕ → ℚ
| 0 => 2024
| n+1 => f (iter n)
theorem period (n : ℕ) : iter (n+3)=iter n := by
  induction n with
  | zero => norm_num [iter,f]
  | succ n ih => change f (iter (n+3))=f (iter n); rw [ih]
theorem reduce (n : ℕ) : iter (3*n+2)=iter 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show 3*(n+1)+2=3*n+2+3 by omega,period,ih]
theorem answer : -(5/2:ℚ) < iter 2024 ∧ iter 2024 < -(3/2:ℚ) := by
  rw [show 2024=3*674+2 by decide,reduce]
  norm_num [iter,f]

theorem defined_orbit (n : ℕ) : iter n ≠ -2 ∧ iter n ≠ 0 := by
  have h : ∀ k : ℕ, iter (3*k)=iter 0 ∧ iter (3*k+1)=iter 1 ∧ iter (3*k+2)=iter 2 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have a : 3*(k+1)=3*k+3 := by omega
      rw [a,period,show 3*k+3+1=3*k+1+3 by omega,period,show 3*k+3+2=3*k+2+3 by omega,period]
      exact ih
  have H:=h (n/3)
  have hm : n%3<3 := Nat.mod_lt _ (by decide)
  have hn : n=3*(n/3)+n%3 := by omega
  rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with A|A|A
  · rw [show n=3*(n/3) by omega,H.1]; norm_num [iter]
  · rw [show n=3*(n/3)+1 by omega,H.2.1]; norm_num [iter,f]
  · rw [show n=3*(n/3)+2 by omega,H.2.2]; norm_num [iter,f]
theorem zero_hits_pole : f 0 = -2 := by norm_num [f]
#print axioms zero_hits_pole
#print axioms defined_orbit
#print axioms period
#print axioms reduce
#print axioms answer
end LeanMathProofs.Range1651_1700.N1658
