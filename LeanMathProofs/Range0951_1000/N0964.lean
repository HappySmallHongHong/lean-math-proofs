import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
/-!
Sanjiv Subba and Tikaram Subedi, Left Nil Zero Semicommutative rings,
Bol. Soc. Paran. Mat., article 62926, primary manuscript arXiv:2112.11697.
Definition 2.1; Corollary 2.5 (weak semicommutativity).
https://www.periodicos.uem.br/ojs/index.php/BSocParanMat/article/view/62926
A left annihilator is automatically a left ideal; the missing condition for
two-sidedness is stability under right multiplication, expressed below.
-/
namespace LeanMathProofs.Range0951_1000.N0964
def Laws (R : Type*) [Ring R] : Prop :=
  ∀ a : R, IsNilpotent a → ∀ x r : R, x*a=0 → x*r*a=0

theorem weak_square {R : Type*} [Ring R] (h : Laws R)
    (a b r : R) (hab : a*b=0) : (a*r*b)^2=0 := by
  have hba : IsNilpotent (b*a) := by
    refine ⟨2,?_⟩
    calc
      (b*a)^2=b*(a*b)*a := by noncomm_ring
      _=0 := by rw [hab]; simp
  have h0 : a*(b*a)=0 := by rw [← mul_assoc,hab,zero_mul]
  have h1 := h (b*a) hba a r h0
  calc
    (a*r*b)^2=(a*r*(b*a))*r*b := by noncomm_ring
    _=0 := by rw [h1]; simp

theorem weak_semicommutative {R : Type*} [Ring R] (h : Laws R)
    (a b r : R) (hab : a*b=0) : IsNilpotent (a*r*b) :=
  ⟨2,weak_square h a b r hab⟩

theorem commutative_model (R : Type*) [CommRing R] : Laws R := by
  intro a _ x r h
  calc
    x*r*a=(x*a)*r := by ring
    _=0 := by rw [h,zero_mul]

theorem model : Laws (ZMod 4) ∧ IsNilpotent (2 : ZMod 4) ∧ (2 : ZMod 4)≠0 := by
  refine ⟨commutative_model _,⟨2,by decide⟩,by decide⟩
#print axioms weak_square
#print axioms weak_semicommutative
#print axioms commutative_model
#print axioms model
end LeanMathProofs.Range0951_1000.N0964
