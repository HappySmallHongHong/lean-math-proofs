import Mathlib

namespace LeanMathProofs.Range1551_1600.N1592

/-- Octahedron face-edge adjacency (cube graph).
z neighbors the three printed labels -20,-56,0; w is opposite z.
v,x,y are the remaining three faces, opposite - respectively 0,-56,-20. -/
def valid (x v w y z : ℤ) : Prop :=
  z=(-20)+(-56)+0 ∧ (-56)=y+z+v ∧ 0=x+y+z ∧ (-20)=v+x+z ∧
  v=(-56)+(-20)+w ∧ x=0+(-20)+w ∧ y=(-56)+0+w ∧ w=v+x+y

theorem unique (x v w y z : ℤ) (h : valid x v w y z) :
    x=56 ∧ v=0 ∧ w=76 ∧ y=20 ∧ z= -76 := by
  unfold valid at h
  omega

theorem witness : valid 56 0 76 20 (-76) := by norm_num [valid]

#print axioms unique
#print axioms witness

end LeanMathProofs.Range1551_1600.N1592
