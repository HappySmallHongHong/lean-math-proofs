import Mathlib

/- BrennerParityKernel — Photonics 2024 Eq B=sum(i(x+1,y)-i(x-1,y))²
Finite one-dimensional centered two-step square-difference sum; exact zero characterization, parity-chain constancy and nonconstant alternating witness.
https://www.mdpi.com/2304-6732/11/11/1091 -/
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1801_1850.N1824
def energy (n : ℕ) (x : ℕ → ℝ) := ∑ i ∈ Finset.range n, (x (i+2)-x i)^2
theorem zero_iff_steps (n : ℕ) (x : ℕ → ℝ) :
 energy n x=0 ↔ ∀ i<n, x (i+2)=x i := by
 unfold energy
 constructor
 · intro h i hi
   have hle : (x (i+2)-x i)^2≤∑ j ∈ Finset.range n,(x (j+2)-x j)^2 :=
     Finset.single_le_sum (fun j _ => sq_nonneg (x (j+2)-x j)) (Finset.mem_range.mpr hi)
   have hz : (x (i+2)-x i)^2=0 := by rw [h] at hle; exact le_antisymm hle (sq_nonneg _)
   exact sub_eq_zero.mp (pow_eq_zero hz)
 · intro h
   apply Finset.sum_eq_zero
   intro i hi
   rw [h i (Finset.mem_range.mp hi)]; ring
theorem parity_constant (n : ℕ) (x : ℕ → ℝ) (h : energy n x=0) (k r : ℕ)
 (hk : 2*k+r<n+2) : x (2*k+r)=x r := by
 induction k with
 | zero => simp
 | succ k ih =>
   have hlt : 2*k+r<n := by omega
   have he := (zero_iff_steps n x).mp h (2*k+r) hlt
   rw [show 2*(k+1)+r=2*k+r+2 by omega,he]
   exact ih (by omega)
def alternating (i : ℕ) : ℝ := if i%2=0 then 0 else 1
theorem nonconstant_witness (n : ℕ) : energy n alternating=0 ∧ |alternating 1-alternating 0|=1 := by
 constructor
 · apply (zero_iff_steps n alternating).2
   intro i hi
   unfold alternating
   rw [show (i+2)%2=i%2 by omega]
 · norm_num [alternating]
#print axioms zero_iff_steps
#print axioms parity_constant
#print axioms nonconstant_witness
end LeanMathProofs.Range1801_1850.N1824
