import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Tactic
namespace LeanMathProofs.Range0701_0750.N0742
def ZhouNilClean (R : Type*) [Ring R] : Prop :=
  ∀ a : R, ∃ e f n : R, e^3=e ∧ f^3=f ∧ IsNilpotent n ∧
    Commute e f ∧ Commute e n ∧ Commute f n ∧ a=e+f+n

theorem polynomial_sum {R : Type*} [CommRing R] (e f : R)
    (he : e^3=e) (hf : f^3=f) : (e+f)^5-5*(e+f)^3+4*(e+f)=0 := by
  linear_combination (e^2+5*e*f+10*f^2-4)*he +
    (10*e^2+5*e*f+f^2-4)*hf
theorem polynomial_nilpotent {R : Type*} [CommRing R] (h : ZhouNilClean R) (a : R) :
    IsNilpotent (a^5-5*a^3+4*a) := by
  obtain ⟨e,f,n,he,hf,hn,_,_,_,rfl⟩ := h a
  let p := e+f
  change IsNilpotent ((p+n)^5-5*(p+n)^3+4*(p+n))
  have hp : p^5-5*p^3+4*p=0 := polynomial_sum e f he hf
  have eq : (p+n)^5-5*(p+n)^3+4*(p+n) =
      (5*p^4+10*p^3*n+10*p^2*n^2+5*p*n^3+n^4-15*p^2-15*p*n-5*n^2+4)*n := by
    linear_combination hp
  rw [eq]
  exact (Commute.all _ _).isNilpotent_mul_right hn

theorem model : ZhouNilClean (ZMod 5) := by
  intro a
  have h : ∀ a : ZMod 5, ∃ e f : ZMod 5, e^3=e ∧ f^3=f ∧ a=e+f := by decide +kernel
  obtain ⟨e,f,he,hf,ha⟩ := h a
  exact ⟨e,f,0,he,hf,⟨1,by simp⟩,Commute.all _ _,Commute.all _ _,Commute.all _ _,by simpa using ha⟩
#print axioms polynomial_sum
#print axioms polynomial_nilpotent
#print axioms model
end LeanMathProofs.Range0701_0750.N0742
