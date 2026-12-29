import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0651_0700.N0678
/-- Danchev–McGovern, Commutative weakly nil clean unital rings (2015),
https://home.fau.edu/wmcgove1/web/papers/DM2015.pdf.
Not the alternative eRa definition used in a different paper. -/
def Weak (R : Type*) [CommRing R] : Prop :=
  ∀ a : R, ∃ n e : R, IsNilpotent n ∧ e*e=e ∧ (a=n+e ∨ a=n-e)
variable {R : Type*} [CommRing R]
theorem cubic_difference_nilpotent (h : Weak R) (a : R) : IsNilpotent (a^3-a) := by
  obtain ⟨n,e,hn,he,ha⟩ := h a
  have he2 : e^2=e := by simpa [pow_two] using he
  have he3 : e^3=e := by rw [pow_succ,he2,he]
  rcases ha with rfl|rfl
  · have hf : (n+e)^3-(n+e)=n*(n^2+3*n*e+3*e^2-1) := by
      calc
        _ = n*(n^2+3*n*e+3*e^2-1)+(e^3-e) := by ring
        _ = _ := by rw [he3]; ring
    rw [hf]
    exact (Commute.all _ _).isNilpotent_mul_left hn
  · have hf : (n-e)^3-(n-e)=n*(n^2-3*n*e+3*e^2-1) := by
      calc
        _ = n*(n^2-3*n*e+3*e^2-1)-(e^3-e) := by ring
        _ = _ := by rw [he3]; ring
    rw [hf]
    exact (Commute.all _ _).isNilpotent_mul_left hn
theorem reduced_cube (h : Weak R) [IsReduced R] (a : R) : a^3=a :=
  sub_eq_zero.mp (cubic_difference_nilpotent h a).eq_zero
theorem domain_cases [IsDomain R] (h : Weak R) (a : R) :
    a=0 ∨ a=1 ∨ a= -1 := by
  obtain ⟨n,e,hn,he,ha⟩ := h a
  have hz : n=0 := hn.eq_zero
  have hfac : e*(e-1)=0 := by rw [mul_sub,mul_one,he,sub_self]
  rcases mul_eq_zero.mp hfac with h0|h1
  · rcases ha with ha|ha <;> simp [hz,h0] at ha <;> simp [ha]
  · have h1' : e=1 := sub_eq_zero.mp h1
    rcases ha with ha|ha <;> simp [hz,h1'] at ha <;> simp [ha]
theorem model : Weak (ZMod 3) := by
  intro a
  fin_cases a
  · exact ⟨0,0,IsNilpotent.zero,by simp,Or.inl (by change (0:ZMod 3)=0+0; decide)⟩
  · exact ⟨0,1,IsNilpotent.zero,by simp,Or.inl (by change (1:ZMod 3)=0+1; decide)⟩
  · exact ⟨0,1,IsNilpotent.zero,by simp,Or.inr (by change (2:ZMod 3)=0-1; decide)⟩
theorem model_not_nilclean : ¬ (∀ a : ZMod 3, ∃ n e : ZMod 3,
    IsNilpotent n ∧ e*e=e ∧ a=n+e) := by
  intro h
  obtain ⟨n,e,hn,he,ha⟩ := h 2
  have hz : n=0 := hn.eq_zero
  simp [hz] at ha
  rw [← ha] at he
  exact (by decide : (4:ZMod 3)≠2) (by simpa using he)
#print axioms cubic_difference_nilpotent
#print axioms domain_cases
#print axioms model
#print axioms model_not_nilclean
end LeanMathProofs.Range0651_0700.N0678
