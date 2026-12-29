import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Tactic.Ring
/-! Hasse–Schmidt derivations of infinite length over the integer base
(additive homomorphisms are automatically integer-linear), Def1.1.1,
https://idus.us.es/server/api/core/bitstreams/24b8adfd-de4a-476b-8704-2c4743678f54/content#page=15 .
Abstract family with convolution law, not already-existing polynomial
Hasse derivative definition; instantiate using Mathlib polynomial lemma. -/
namespace LeanMathProofs.Range0501_0550.N0545
open scoped BigOperators
open Finset (antidiagonal)
structure HS (R : Type) [CommRing R] where
  D : Nat→R→+R
  head : ∀ x,D 0 x=x
  product : ∀ n x y,D n (x*y)=∑ ij ∈ antidiagonal n,D ij.1 x*D ij.2 y
variable {R : Type} [CommRing R] (S : HS R)
theorem oneLeibniz (x y : R) : S.D 1 (x*y)=S.D 1 x*y+x*S.D 1 y := by
  have e : antidiagonal 1 = {(0,1),(1,0)} := by decide
  rw [S.product,e]
  simp [S.head,add_comm]
theorem twoLeibniz (x y : R) : S.D 2 (x*y)=S.D 2 x*y+S.D 1 x*S.D 1 y+x*S.D 2 y := by
  have e : antidiagonal 2 = {(0,2),(1,1),(2,0)} := by decide
  rw [S.product,e]
  rw [Finset.sum_insert (by decide : ((0,2):Nat×Nat) ∉ ({(1,1),(2,0)} : Finset (Nat×Nat))),
    Finset.sum_insert (by decide : ((1,1):Nat×Nat) ∉ ({(2,0)} : Finset (Nat×Nat))),Finset.sum_singleton]
  simp only [S.head]; ring
def defect (x : R) : R := S.D 1 (S.D 1 x)-2*S.D 2 x
theorem defectLeibniz (x y : R) : defect S (x*y)=defect S x*y+x*defect S y := by
  unfold defect
  rw [oneLeibniz, twoLeibniz,map_add,oneLeibniz,oneLeibniz]
  ring
noncomputable def model : HS (Polynomial ℤ) where
  D := fun n=>(Polynomial.hasseDeriv n).toAddMonoidHom
  head:=Polynomial.hasseDeriv_zero'
  product:=fun n x y=>Polynomial.hasseDeriv_mul (k:=n) x y
#print axioms oneLeibniz
#print axioms defectLeibniz
#print axioms model
end LeanMathProofs.Range0501_0550.N0545
