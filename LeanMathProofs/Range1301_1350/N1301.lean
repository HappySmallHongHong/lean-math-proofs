import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Trace
namespace LeanMathProofs.Range1301_1350.N1301
open scoped BigOperators
-- Ding, Integers 25 (2025), A98, Lemmas 1 and 2, pp.4–5 (matrix trace expression).
def M (i s : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![(i:ℝ)+1, 2*(s:ℝ)-(i:ℝ)]
private theorem traceM (i s k : ℕ) :
    Matrix.trace (M i s ^ k) = ((i:ℝ)+1)^k+(2*(s:ℝ)-(i:ℝ))^k := by
  unfold M
  rw [Matrix.diagonal_pow,Matrix.trace_diagonal,Fin.sum_univ_two]
  rfl
theorem even (s k : ℕ) :
    (∑ i∈Finset.range (2*s), ((i:ℝ)+1)^k) =
    ∑ i∈Finset.range s, Matrix.trace (M i s ^k) := by
  rw [show 2*s=s+s by omega, Finset.sum_range_add]
  trans (∑ i∈Finset.range s, ((i:ℝ)+1)^k)+(∑ i∈Finset.range s,(2*(s:ℝ)-(i:ℝ))^k)
  · congr 1
    rw [← Finset.sum_range_reflect (fun i : ℕ => (((s+i:ℕ):ℝ)+1)^k) s]
    apply Finset.sum_congr rfl
    intro i hi
    have his : i<s := Finset.mem_range.mp hi
    congr 1
    have h : s+(s-1-i)+1=2*s-i := by omega
    push_cast
    have hh : (((s-1-i:ℕ):ℝ))=(s:ℝ)-1-(i:ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
    rw [hh]; ring
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i hi => (traceM i s k).symm)
theorem odd (s k : ℕ) :
    (∑ i∈Finset.range (2*s+1), ((i:ℝ)+1)^k) =
    (∑ i∈Finset.range s, Matrix.trace (M i s ^k)) + ((2*s+1:ℕ):ℝ)^k := by
  rw [Finset.sum_range_succ, even]
  push_cast
  rfl
#print axioms even
#print axioms odd
end LeanMathProofs.Range1301_1350.N1301
