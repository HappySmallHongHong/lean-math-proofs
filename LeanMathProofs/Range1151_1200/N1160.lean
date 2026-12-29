import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
/- Anderson–Chun, Associate elements in commutative rings, Rocky Mountain J Math 44 (2014),
DOI 10.1216/RMJ-2014-44-3-717. Weak présimplifiability and indecomposability.
-/
namespace LeanMathProofs.Range1151_1200.N1160
variable {R : Type*} [CommRing R]
def Regular (a : R) : Prop := ∀ b : R, a*b=0 → b=0
def Weak : Prop := ∀ a b : R, a=a*b → a=0 ∨ Regular b
def Presimplifiable : Prop := ∀ a b : R, a=a*b → a=0 ∨ IsUnit b
theorem zero_divisor_criterion : Weak (R:=R) ↔
    ∀ b : R, ¬ Regular b → Regular (1-b) := by
  constructor
  · intro h b hb a ha
    have he : a=a*b := by rw [sub_mul, one_mul] at ha; simpa [mul_comm] using sub_eq_zero.mp ha
    exact (h a b he).resolve_right hb
  · intro h a b he
    by_cases hb : Regular b
    · exact Or.inr hb
    · left
      exact h b hb a (by rw [sub_mul,one_mul,mul_comm b a,←he,sub_self])
theorem no_nontrivial_idempotent (h : Weak (R:=R)) (e : R) (he : e*e=e) :
    e=0 ∨ e=1 := by
  rcases h e e he.symm with hz|hr
  · exact Or.inl hz
  · right
    have : e*(e-1)=0 := by rw [mul_sub,he,mul_one,sub_self]
    exact sub_eq_zero.mp (hr _ this)
theorem domain_model [IsDomain R] : Weak (R:=R) := by
  intro a b hab
  by_cases ha : a=0
  · exact Or.inl ha
  · right
    have hb : b=1 := by
      have hz : a*(b-1)=0 := by rw [mul_sub,mul_one,←hab,sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left ha)
    simp [Regular,hb]
theorem product_counterexample : ¬Weak (R:=ℤ × ℤ) := by
  intro h
  have hh := no_nontrivial_idempotent h (1,0) (by decide)
  rcases hh with h|h
  · exact (by decide : ((1,0) : ℤ × ℤ) ≠ 0) h
  · exact (by decide : ((1,0) : ℤ × ℤ) ≠ 1) h
#print axioms zero_divisor_criterion
#print axioms no_nontrivial_idempotent
#print axioms domain_model
theorem zmod_four_model : Weak (R:=ZMod 4) := by unfold Weak Regular; decide
#print axioms zmod_four_model
#print axioms product_counterexample
end LeanMathProofs.Range1151_1200.N1160
