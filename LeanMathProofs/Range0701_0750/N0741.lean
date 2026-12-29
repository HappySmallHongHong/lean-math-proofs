import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0701_0750.N0741
def WeaklyTripotent (R : Type*) [Ring R] : Prop :=
  ∀ x : R, x^3=x ∨ (1+x)^3=1+x
variable {R : Type*} [Ring R]
theorem twentyfour_zero (h : WeaklyTripotent R) : (24:R)=0 := by
  rcases h 2 with h2|h3
  · calc
      (24:R) = 4*((2:R)^3-2) := by norm_num
      _ = 0 := by rw [h2,sub_self,mul_zero]
  · calc
      (24:R) = (1+2)^3-(1+2) := by norm_num
      _ = 0 := by rw [h3,sub_self]
theorem char3_tripotent (h : WeaklyTripotent R) (h3 : (3:R)=0) (x : R) : x^3=x := by
  rcases h x with h|h
  · exact h
  · have e : (1+x)^3=1+(3:R)*x+(3:R)*x^2+x^3 := by noncomm_ring
    rw [h3,zero_mul,zero_mul,add_zero,add_zero] at e
    rw [e] at h
    exact add_left_cancel h
theorem minus_equivalence : WeaklyTripotent R ↔ ∀ x : R, x^3=x ∨ (1-x)^3=1-x := by
  constructor
  · intro h x
    rcases h (-x) with hx|hx
    · left
      have he : (-x)^3 = -(x^3) := by noncomm_ring
      rw [he] at hx
      exact neg_injective hx
    · right; simpa [sub_eq_add_neg] using hx
  · intro h x
    rcases h (-x) with hx|hx
    · left
      have he : (-x)^3 = -(x^3) := by noncomm_ring
      rw [he] at hx
      exact neg_injective hx
    · right; simpa using hx
theorem model : WeaklyTripotent (ZMod 4) := by unfold WeaklyTripotent; decide +kernel
theorem not_tripotent : (2:ZMod 4)^3≠2 := by decide
#print axioms twentyfour_zero
#print axioms char3_tripotent
#print axioms minus_equivalence
#print axioms model
#print axioms not_tripotent
end LeanMathProofs.Range0701_0750.N0741
