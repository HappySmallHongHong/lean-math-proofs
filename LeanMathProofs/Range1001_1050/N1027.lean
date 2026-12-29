import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
/- E. Ö. Mersin, The exponential form of the Frank matrix,
 JMI20 (2026), Theorem 13 p109, doi:10.7153/jmi-2026-20-07.
 Frobenius norm squared; source takes its nonnegative square root.
 Zero-based indexing of the matrix, and the displayed sum i=3,...,n+1
 is indexed k=i-3. -/
namespace LeanMathProofs.Range1001_1050.N1027
open scoped BigOperators
def entry (n:ℕ) (a:ℝ) (i j:ℕ) : ℝ :=
  if j ≤ i + 1 then a^(n-max i j) else 0
def frobSq (n:ℕ) (a:ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (entry n a i j)^2
private theorem old (n:ℕ) (a:ℝ) (i j:ℕ) (hi:i<n) (hj:j<n):
    entry (n+1) a i j=a*entry n a i j := by
  unfold entry
  split_ifs
  · have H:n+1-max i j=n-max i j+1:=by omega
    rw [H,pow_succ']
  · ring
private theorem col (n:ℕ) (a:ℝ) (hn:0<n) :
    ∑ i ∈ Finset.range n, (entry (n+1) a i n)^2=a^2 := by
  rw [Finset.sum_eq_single (n-1)]
  · simp [entry,show n≤n-1+1 by omega,show max (n-1) n=n by omega]
  · intro b hb hne
    simp [entry,show ¬ n≤b+1 by have:=Finset.mem_range.mp hb;omega]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim
private theorem lastrow (n:ℕ) (a:ℝ) :
    ∑ j ∈ Finset.range (n+1), (entry (n+1) a n j)^2=(n+1:ℝ)*a^2 := by
  calc
    _=∑ j ∈ Finset.range (n+1), a^2:=by
      apply Finset.sum_congr rfl
      intro j hj
      have H:=Finset.mem_range.mp hj
      simp [entry,show j≤n+1 by omega,show max n j=n by omega]
    _=_:=by simp
private theorem recurrence (n:ℕ) (a:ℝ) (hn:0<n):
    frobSq (n+1) a=a^2*frobSq n a+(n+2:ℝ)*a^2 := by
  unfold frobSq
  rw [Finset.sum_range_succ _ n,lastrow]
  have H : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (n+1), (entry (n+1) a i j)^2 =
      a^2 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (entry n a i j)^2 +
      ∑ i ∈ Finset.range n, (entry (n+1) a i n)^2 := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_range_succ _ n,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [old n a i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)]
    ring
  rw [H,col n a hn]
  ring
theorem solution (n:ℕ) (a:ℝ) (hn:0<n) :
    frobSq n a=a^(2*n)+∑ k ∈ Finset.range (n-1), (k+3:ℝ)*a^(2*(n-1-k)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h:n=0
    · subst n; norm_num [frobSq,entry]
    · have hp:0<n:=by omega
      rw [recurrence _ _ hp,ih hp]

      have H:n+1-1=n:=by omega
      rw [H]
      have E:a^(2*(n+1))=a^2*a^(2*n):=by
        rw [show 2*(n+1)=2+2*n by omega,pow_add]
      rw [E]
      have T:∑ k ∈ Finset.range n, (k+3:ℝ)*a^(2*(n-k)) =
        a^2*∑ k ∈ Finset.range (n-1), (k+3:ℝ)*a^(2*(n-1-k))+(n+2:ℝ)*a^2 := by
        have he : Finset.range n=Finset.range (n-1+1):=by congr;omega
        rw [he,Finset.sum_range_succ]
        have M:∑ k ∈ Finset.range (n-1), (k+3:ℝ)*a^(2*(n-k)) =
          a^2*∑ k ∈ Finset.range (n-1), (k+3:ℝ)*a^(2*(n-1-k)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          have H:=Finset.mem_range.mp hk
          rw [show 2*(n-k)=2+2*(n-1-k) by omega,pow_add]
          ring
        rw [M]
        have hh:((n-1:ℕ):ℝ)+3=n+2:=by exact_mod_cast (show n-1+3=n+2 by omega)
        rw [hh,show 2*(n-(n-1))=2 by omega]
      rw [T]
      ring
#print axioms solution
end LeanMathProofs.Range1001_1050.N1027
