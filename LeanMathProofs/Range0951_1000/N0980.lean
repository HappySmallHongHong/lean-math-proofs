import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Units
import Mathlib.Tactic
/-!
W. K. Nicholson and Y. Zhou, Rings in which elements are uniquely the sum of
an idempotent and a unit, Glasgow Math J 46(2) (2004) 227–236.
DOI: 10.1017/S0017089504001727. Definition, Lemma 4 and Corollary 5.
A clean decomposition a=e+u is uniquely determined by its idempotent e;
the unit is then necessarily a-e.
-/
namespace LeanMathProofs.Range0951_1000.N0980
def Laws (R : Type*) [Ring R] : Prop := ∀ a : R, ∃! e : R, e*e=e ∧ IsUnit (a-e)

theorem unit_one_sub_squarezero {R : Type*} [Ring R] (x : R) (h : x*x=0) :
    IsUnit (1-x) := by
  let u : Rˣ := ⟨1-x,1+x,by
    calc
      (1-x)*(1+x)=1-x*x := by noncomm_ring
      _=1 := by rw [h,sub_zero],by
    calc
      (1+x)*(1-x)=1-x*x := by noncomm_ring
      _=1 := by rw [h,sub_zero]⟩
  exact ⟨u,rfl⟩

theorem idempotent_central {R : Type*} [Ring R] (h : Laws R)
    (e : R) (he : e*e=e) (r : R) : e*r=r*e := by
  have zero_of_perturbation (x : R) (hx : x*x=0)
      (hf : (e+x)*(e+x)=e+x) : x=0 := by
    obtain ⟨f,hf',hu⟩ := h (e+1)
    have hE : e*e=e ∧ IsUnit ((e+1)-e) := ⟨he,by simp⟩
    have hX : (e+x)*(e+x)=e+x ∧ IsUnit ((e+1)-(e+x)) :=
      ⟨hf,by
        rw [show (e+1)-(e+x)=1-x by noncomm_ring]
        exact unit_one_sub_squarezero x hx⟩
    have h1 := hu e hE
    have h2 := hu (e+x) hX
    have heq : e+x=e := h2.trans h1.symm
    exact add_left_cancel (heq.trans (add_zero e).symm)
  let x := e*r-e*r*e
  have hxe : x*e=0 := by
    dsimp [x]
    calc
      (e*r-e*r*e)*e=e*r*e-e*r*(e*e) := by noncomm_ring
      _=0 := by rw [he]; simp
  have hex : e*x=x := by
    dsimp [x]
    calc
      e*(e*r-e*r*e)=(e*e)*r-(e*e)*r*e := by noncomm_ring
      _=e*r-e*r*e := by rw [he]
  have hx2 : x*x=0 := by
    calc
      x*x=x*(e*x) := by rw [hex]
      _=(x*e)*x := by rw [mul_assoc]
      _=0 := by rw [hxe,zero_mul]
  have hfx : (e+x)*(e+x)=e+x := by
    rw [show (e+x)*(e+x)=e*e+e*x+x*e+x*x by noncomm_ring,he,hex,hxe,hx2]
    simp
  have hx := zero_of_perturbation x hx2 hfx
  let y := r*e-e*r*e
  have hey : e*y=0 := by
    dsimp [y]
    calc
      e*(r*e-e*r*e)=e*r*e-(e*e)*r*e := by noncomm_ring
      _=0 := by rw [he]; simp
  have hye : y*e=y := by
    dsimp [y]
    calc
      (r*e-e*r*e)*e=r*(e*e)-e*r*(e*e) := by noncomm_ring
      _=r*e-e*r*e := by rw [he]
  have hy2 : y*y=0 := by
    calc
      y*y=(y*e)*y := by rw [hye]
      _=y*(e*y) := by rw [mul_assoc]
      _=0 := by rw [hey,mul_zero]
  have hfy : (e+y)*(e+y)=e+y := by
    rw [show (e+y)*(e+y)=e*e+e*y+y*e+y*y by noncomm_ring,he,hey,hye,hy2]
    simp
  have hy := zero_of_perturbation y hy2 hfy
  change e*r-e*r*e=0 at hx
  change r*e-e*r*e=0 at hy
  exact (sub_eq_zero.mp hx).trans (sub_eq_zero.mp hy).symm

theorem directly_finite {R : Type*} [Ring R] (h : Laws R)
    (a b : R) (hab : a*b=1) : b*a=1 := by
  have he : (b*a)*(b*a)=b*a := by
    calc
      (b*a)*(b*a)=b*(a*b)*a := by noncomm_ring
      _=b*a := by rw [hab,mul_one]
  have hc:=idempotent_central h (b*a) he a
  calc
    b*a=(b*a)*(a*b) := by rw [hab,mul_one]
    _ = ((b*a)*a)*b := by noncomm_ring
    _=(a*(b*a))*b := by rw [hc]
    _=(a*b)*(a*b) := by noncomm_ring
    _=1 := by simp [hab]

theorem model : Laws (ZMod 2) := by
  intro a
  fin_cases a
  · refine ⟨1,?_,?_⟩
    · constructor
      · decide
      · rw [isUnit_iff_ne_zero]; decide
    · intro e he
      fin_cases e <;> simp_all [isUnit_iff_ne_zero]
  · refine ⟨0,?_,?_⟩
    · constructor
      · decide
      · rw [isUnit_iff_ne_zero]; decide
    · intro e he
      fin_cases e <;> simp_all [isUnit_iff_ne_zero]
#print axioms unit_one_sub_squarezero
#print axioms idempotent_central
#print axioms directly_finite
#print axioms model
end LeanMathProofs.Range0951_1000.N0980
