import Mathlib
/-! Lin–Wang DML15 (2025), Cor3.1 p43. K4 coalescence K4 (one shared vertex, NOT graph corona), exact Laplacian spectrum witness family and conditional eigenvalue-sum bound for all k. -/
namespace LeanMathProofs.Range1901_1950.N1931
open Matrix
def adj (i j : Fin 7) : Bool := decide (i ≠ j ∧ (i=0 ∨ j=0 ∨ (i.val ≤ 3 ∧ j.val ≤ 3) ∨ (4 ≤ i.val ∧ 4 ≤ j.val)))
def L : Matrix (Fin 7) (Fin 7) ℤ := fun i j => if i=j then if i=0 then 6 else 3 else if adj i j then -1 else 0
def basis : Fin 7 → Fin 7 → ℤ := ![![6,-1,-1,-1,-1,-1,-1], ![0,1,-1,0,0,0,0], ![0,1,1,-2,0,0,0], ![0,0,0,0,1,-1,0], ![0,0,0,0,1,1,-2], ![0,1,1,1,-1,-1,-1], ![1,1,1,1,1,1,1]]
def ev : Fin 7 → ℤ := ![7,4,4,4,4,1,0]
theorem eigenvectors : ∀ i : Fin 7, L.mulVec (basis i)=ev i • basis i := by decide
theorem edge_count : (((Finset.univ : Finset (Fin 7)).product Finset.univ).filter (fun p=>p.1<p.2 ∧ adj p.1 p.2 = true)).card=12 := by decide
theorem sums : ∀ k : Fin 8, ((([7,4,4,4,4,1,0]:List ℕ).take k.val).sum)*2≤24+k.val*(k.val+1) := by decide
open Finset
theorem orthogonal : ∀ i j : Fin 7, i≠j → (∑ k : Fin 7, basis i k*basis j k)=0 := by decide
theorem norm_nonzero : ∀ i : Fin 7, (∑ k : Fin 7, basis i k*basis i k)≠0 := by decide
theorem independent (c : Fin 7 → ℤ) (h : ∀ j:Fin 7, ∑ i:Fin 7,c i*basis i j=0) : ∀ i, c i=0 := by
 intro k
 have H : (∑ j : Fin 7, (∑ i : Fin 7, c i*basis i j)*basis k j)=0 := by simp [h]
 simp_rw [Finset.sum_mul] at H
 rw [Finset.sum_comm] at H
 have E : (∑ i : Fin 7, ∑ j : Fin 7, c i*basis i j*basis k j) = ∑ i : Fin 7, c i*(∑ j : Fin 7,basis i j*basis k j) := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring
 rw [E, Finset.sum_eq_single k] at H
 · exact (mul_eq_zero.mp H).resolve_right (norm_nonzero k)
 · intro b hb hne;rw [orthogonal b k hne,mul_zero]
 · simp
#print axioms LeanMathProofs.Range1901_1950.N1931.eigenvectors
#print axioms LeanMathProofs.Range1901_1950.N1931.edge_count
#print axioms LeanMathProofs.Range1901_1950.N1931.sums
#print axioms LeanMathProofs.Range1901_1950.N1931.orthogonal
#print axioms LeanMathProofs.Range1901_1950.N1931.norm_nonzero
#print axioms LeanMathProofs.Range1901_1950.N1931.independent
end LeanMathProofs.Range1901_1950.N1931
