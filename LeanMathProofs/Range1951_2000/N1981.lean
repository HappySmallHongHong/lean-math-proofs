import Mathlib
/-! Prithiv K–V. Balakumar, INTEGERS26 (2026) A134, Definition1, source example and Table1 pp3–4. Exact limited scope: Executable proper-divisor fuel recurrence for prime recursive weighted counts with finite primality test. For arbitrary weight x, exact P_x(12)=3·2^x+2·3^x; source table P_0 for n1..12, additional prime-power27 certificate. No unrestricted prime divisor formula or proof of general primality-test equivalence. -/
namespace LeanMathProofs.Range1951_2000.N1981

def primeB (n:ℕ) : Bool := decide (n>1) && (List.range (n-2)).all (fun k=>n%(k+2)≠0)
def P : ℕ → ℕ → ℕ → ℕ
| 0,_,_ => 0
| fuel+1,x,n => if primeB n then n^x else
  ((List.range (n-1)).map fun i => if n%(i+1)=0 then P fuel x (i+1) else 0).sum
def recprime (x n:ℕ) := P n x n
theorem source12 (x:ℕ) : recprime x 12=3*2^x+2*3^x := by
  unfold recprime P primeB
  simp [P,primeB,List.range_succ]
  have e4 : ¬ ∀ x < 2, ¬4 % (x + 2) = 0 := by intro h; exact h 0 (by decide) (by decide)
  have e6 : ¬ ∀ x < 4, ¬6 % (x + 2) = 0 := by intro h; exact h 0 (by decide) (by decide)
  rw [if_neg e4,if_neg e6]
  ring
theorem table_small : (List.range 12).map (fun k=>recprime 0 (k+1))=[0,1,1,1,1,2,1,2,1,2,1,5] := by decide
theorem prime_power_example : recprime 0 27=2 ∧ recprime 1 27=6 ∧ recprime 2 27=18 := by decide

#print axioms LeanMathProofs.Range1951_2000.N1981.source12
#print axioms LeanMathProofs.Range1951_2000.N1981.table_small
#print axioms LeanMathProofs.Range1951_2000.N1981.prime_power_example
end LeanMathProofs.Range1951_2000.N1981
