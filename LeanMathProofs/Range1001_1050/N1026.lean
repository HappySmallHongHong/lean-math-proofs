import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
/- Mersin JMI20 (2026), Theorem 4 pp94–95,
 DOI 10.7153/jmi-2026-20-07. Exponential Frank determinant via simultaneous
 subtraction from each column of its immediate successor; the product
 uses descending exponents (equivalent to paper's ascending 2,...,n). -/
namespace LeanMathProofs.Range1001_1050.N1026
open scoped BigOperators
open Matrix
def Frank (n:ℕ) (a:ℝ):Matrix (Fin n) (Fin n) ℝ :=
  fun i j=>if j.val ≤ i.val + 1 then a^(n-max i.val j.val) else 0
def shift (n:ℕ):Matrix (Fin n) (Fin n) ℝ :=
  fun i j=>if i.val=j.val+1 then 1 else 0
private theorem det_unit (n:ℕ):((1:Matrix (Fin n) (Fin n) ℝ)-shift n).det=1 := by
  classical
  have H:((1:Matrix (Fin n) (Fin n) ℝ)-shift n).BlockTriangular OrderDual.toDual:=by
    intro i j h
    change i.val<j.val at h
    simp [shift,Matrix.one_apply,show i≠j by intro e;subst j;omega,show i.val≠j.val+1 by omega]
  rw [Matrix.det_of_lowerTriangular _ H]
  simp [shift,Matrix.one_apply]
private theorem mul_shift (n:ℕ) (a:ℝ) (i j:Fin n):
    (Frank n a * shift n) i j =
    if h:j.val+1<n then Frank n a i ⟨j.val+1,h⟩ else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases h:j.val+1<n
  · rw [dif_pos h,Finset.sum_eq_single ⟨j.val+1,h⟩]
    · simp [shift]
    · intro b _ hne
      have H:b.val≠j.val+1:=by intro e;apply hne;exact Fin.ext e
      simp [shift,H]
    · simp
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro b _
    have H:b.val≠j.val+1:=by have:=b.isLt;omega
    simp [shift,H]
theorem solution (n:ℕ) (a:ℝ):
    (Frank (n+1) a).det=a * ∏ i:Fin n, (a^(n+1-i.val)-a^(n-i.val)) := by
  classical
  let N:=n+1
  let T:Matrix (Fin N) (Fin N) ℝ := Frank N a*(1-shift N)
  have Hdet:T.det=(Frank N a).det:=by
    dsimp [T]
    rw [Matrix.det_mul,det_unit,mul_one]
  have Hentry (i j:Fin N): T i j=Frank N a i j-
      (if h:j.val+1<N then Frank N a i ⟨j.val+1,h⟩ else 0) := by
    dsimp [T]
    rw [mul_sub,mul_one,Matrix.sub_apply,mul_shift]
  have Htri:T.BlockTriangular id:=by
    intro i j h
    change j.val < i.val at h
    rw [Hentry]
    have hj:j.val+1<N:=by have:=i.isLt;omega
    rw [dif_pos hj]
    simp [Frank,show j.val ≤ i.val+1 by omega,show j.val+1 ≤ i.val+1 by omega,
      show j ≤ i by exact Fin.le_iff_val_le_val.mpr (by omega),
      show max i.val j.val=i.val by omega,show max i.val (j.val+1)=i.val by omega]
  rw [←Hdet,Matrix.det_of_upperTriangular Htri,Fin.prod_univ_castSucc]
  have hlast:T (Fin.last n) (Fin.last n)=a:=by
    rw [Hentry]
    simp [N,Frank]
  rw [hlast,mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Hentry]
  have hi:i.castSucc.val+1<N:=by have:=i.isLt;dsimp [N];omega
  rw [dif_pos hi]
  simp [Frank,N,show n+1-(i.val+1)=n-i.val by omega]
#print axioms solution
end LeanMathProofs.Range1001_1050.N1026
