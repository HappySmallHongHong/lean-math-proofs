import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
/-! Weak symmetric rings, Symmetry 16 (2024), 1693, §4,
https://doi.org/10.3390/sym16121693.
The nilpotent hypothesis, rather than zero product, distinguishes the
definition from generalized weakly symmetric rings. Derive cyclic and
all three-factor permutations, and the reduced specialization. -/
namespace LeanMathProofs.Range1001_1050.N1037
def Laws (R : Type*) [Ring R] := ∀ a b c : R, IsNilpotent (a*b*c) → IsNilpotent (a*c*b)
theorem cyclic {R : Type*} [Ring R] (a b : R) (h : IsNilpotent (a*b)) : IsNilpotent (b*a) := by
  obtain ⟨n,hn⟩:=h
  have e (k : ℕ) : (b*a)^(k+1)=b*(a*b)^k*a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,ih,pow_succ]
      noncomm_ring
  exact ⟨n+1,by rw [e,hn,mul_zero,zero_mul]⟩
theorem firstSwap {R : Type*} [Ring R] (H : Laws R) (a b c : R)
    (h : IsNilpotent (a*b*c)) : IsNilpotent (b*a*c) := by
  have h1 : IsNilpotent (c*a*b) := by
    simpa only [mul_assoc] using cyclic (a*b) c h
  have h2 := H c a b h1
  simpa only [mul_assoc] using cyclic c (b*a) (by simpa only [mul_assoc] using h2)
theorem allOrders {R : Type*} [Ring R] (H : Laws R) (a b c : R)
    (h : IsNilpotent (a*b*c)) :
    IsNilpotent (a*c*b) ∧ IsNilpotent (b*a*c) ∧ IsNilpotent (b*c*a) ∧
    IsNilpotent (c*a*b) ∧ IsNilpotent (c*b*a) := by
  refine ⟨H a b c h,firstSwap H a b c h,?_,?_,?_⟩
  · simpa only [mul_assoc] using cyclic a (b*c) (by simpa only [mul_assoc] using h)
  · simpa only [mul_assoc] using cyclic (a*b) c h
  · exact H c a b (by simpa only [mul_assoc] using cyclic (a*b) c h)
theorem reducedSymmetric {R : Type*} [Ring R] (H : Laws R)
    (red : ∀ x : R, IsNilpotent x → x=0) (a b c : R) (h : a*b*c=0) : a*c*b=0 :=
  by
  apply red
  apply H
  rw [h]
  exact IsNilpotent.zero
theorem commutativeModel {R : Type*} [CommRing R] : Laws R := by
  intro a b c h
  simpa only [mul_right_comm a b c] using h
theorem model : Laws (ZMod 4) ∧ IsNilpotent (2 : ZMod 4) ∧ (2 : ZMod 4) ≠ 0 :=
  ⟨commutativeModel,⟨2,by decide⟩,by decide⟩
#print axioms cyclic
#print axioms firstSwap
#print axioms allOrders
#print axioms reducedSymmetric
#print axioms model
end LeanMathProofs.Range1001_1050.N1037
