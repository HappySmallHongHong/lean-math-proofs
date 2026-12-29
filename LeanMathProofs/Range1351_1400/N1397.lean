import Mathlib.Tactic
namespace LeanMathProofs.Range1351_1400.N1397
-- INTEGERS 26 (2026) A103 Lemma 1; the induced exchange for additive function is the next proof step.
def t (n : ℤ) := n*(n+1)/2
theorem exchange (n : ℤ) : n^2+t (n-2)=(n-1)^2+t n := by
  have H : n*(n+1)%2=0 := by
    have h: n%2=0∨n%2=1 := by omega
    rcases h with h|h <;> rw [Int.mul_emod,h] <;> omega
  have H' : (n-2)*(n-2+1)%2=0 := by
    have h: (n-2)%2=0∨(n-2)%2=1 := by omega
    rcases h with h|h <;> rw [Int.mul_emod,h] <;> omega
  have A:=Int.ediv_add_emod (n*(n+1)) 2
  have B:=Int.ediv_add_emod ((n-2)*(n-2+1)) 2
  unfold t
  nlinarith
theorem solution (f : ℤ→ℤ) (h : ∀ u v, 0<u → 0<v → f (u^2+t v)=f (u^2)+f (t v))
    (n : ℤ) (hn : 3≤n) : f (n^2)-f ((n-1)^2)=f (t n)-f (t (n-2)) := by
  have H:=congrArg f (exchange n)
  rw [h n (n-2) (by omega) (by omega),h (n-1) n (by omega) (by omega)] at H
  linarith
#print axioms exchange
#print axioms solution
end LeanMathProofs.Range1351_1400.N1397
