import Mathlib.Tactic

/-! M. Juráš, M. Ursul, J. Algebra Comb. Discrete Appl. 9(1) (2022),
9–15, Lemma 3.1. https://dergipark.org.tr/tr/download/article-file/2186910#page=4
For an associative nilpotent ring of class ≤3, the adjoint (circle) group
commutator equals the ring commutator, circle products of commutators equal
ordinary sums, and commutators are central. We use a*b*c=0 as the
class≤3 hypothesis and construct all group operations explicitly. -/
namespace LeanMathProofs.Range1101_1150.N1138
variable {R : Type*} [NonUnitalRing R]

def circ (a b : R) : R := a+b+a*b
def cinv (a : R) : R := -a+a*a
def rcomm (a b : R) : R := a*b-b*a
def ccomm (a b : R) : R := circ (circ (circ (cinv a) (cinv b)) a) b

theorem circ_assoc (a b c : R) : circ (circ a b) c = circ a (circ b c) := by
  unfold circ; noncomm_ring

theorem circ_inverse (h : ∀ a b c : R,a*b*c=0) (a : R) :
    circ a (cinv a)=0 ∧ circ (cinv a) a=0 := by
  unfold circ cinv
  constructor
  · calc _=a*a*a := by noncomm_ring
         _=0 := h a a a
  · calc _=a*a*a := by noncomm_ring
         _=0 := h a a a

theorem circle_commutator (h : ∀ a b c : R,a*b*c=0) (a b : R) :
    ccomm a b = rcomm a b := by
  have hz : ∀ a b c : R, a*(b*c)=0 := by intro x y z; rw [← mul_assoc,h]
  unfold ccomm circ cinv rcomm
  simp only [add_mul,mul_add,sub_mul,mul_sub,neg_mul,mul_neg,h,hz,
    zero_mul,mul_zero,add_zero,zero_add,sub_zero,neg_zero]
  noncomm_ring

theorem commutators_add (h : ∀ a b c : R,a*b*c=0) (a b c d : R) :
    circ (ccomm a b) (ccomm c d) = rcomm a b + rcomm c d := by
  rw [circle_commutator h,circle_commutator h]
  unfold circ rcomm
  simp only [sub_mul,mul_sub,h,zero_mul,mul_zero,sub_self,add_zero]

theorem commutators_central (h : ∀ a b c : R,a*b*c=0) (a b c : R) :
    circ (ccomm a b) c = circ c (ccomm a b) := by
  rw [circle_commutator h]
  unfold circ rcomm
  simp only [sub_mul,mul_sub,h,← mul_assoc,sub_self,add_zero]
  abel

#print axioms circ_assoc
#print axioms circ_inverse
#print axioms circle_commutator
#print axioms commutators_add
#print axioms commutators_central
end LeanMathProofs.Range1101_1150.N1138
