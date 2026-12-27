import Mathlib.Data.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ConjTranspose
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic
/- AlAhmadi JMI20 (2026) Prop 2.7(2) p874, definitions Eq1.8 p871 and
 Eq2.1 p872. Complex two-dimensional, d=m=1 counterexample.
 Under standard complex conjugation, CWC = entrywise star W.
 The corrected sufficient condition is CWC=W* rather than CW=WC
 (one-coordinate exact repair is proved below for all m). -/
namespace AlAhmadiToralCommutationCounterexample
open scoped BigOperators
open Matrix
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
def W : Mat := !![1,1;0,-1]
def conjEntries (X : Mat):Mat := fun i j=>star (X i j)
theorem commutes : conjEntries W=W := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [W,conjEntries]
theorem toral_one_conjugate : conjEntries W * W=1 := by
  rw [commutes]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [W,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
theorem not_toral_one : Wᴴ * W ≠ 1 := by
  intro h
  have H:=congrArg (fun A:Mat=>A 0 1) h
  norm_num [W,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Matrix.conjTranspose_apply] at H
theorem corrected_general_order {R:Type*} [Ring R] [StarRing R]
    (C:R≃+*R) (W:R) (h:C W=star W) (m:ℕ) :
    (∑ k ∈ Finset.range (m+1),(-1:R)^k*(Nat.choose m k:R)*C (W^k)*W^k)=0 ↔
    (∑ k ∈ Finset.range (m+1),(-1:R)^k*(Nat.choose m k:R)*(star W)^k*W^k)=0 := by
  simp [map_pow,h]
#print axioms commutes
#print axioms toral_one_conjugate
#print axioms not_toral_one
#print axioms corrected_general_order
end AlAhmadiToralCommutationCounterexample
