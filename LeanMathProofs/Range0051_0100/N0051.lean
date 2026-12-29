import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
/-!
# Euclid 2022 Q4(b): all perimeters of two adjoining right triangles
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2022/2022EuclidContest.html
In the quadrilateral, PQ=x, QR=8, RS=x+8, SP=x+3; the common
diagonal QS=d is the hypotenuse of PQS and a leg of QRS. Positive
x,d and the two Pythagorean equations are exactly the length conditions
for the adjoining nondegenerate right triangles in the diagram.
-/
namespace LeanMathProofs.Range0051_0100.N0051
def Config (x d : ℝ) : Prop :=
  0<x ∧ 0<d ∧ d^2=x^2+(x+3)^2 ∧ (x+8)^2=d^2+8^2
theorem possible_perimeters (p : ℝ) :
    (∃ x d : ℝ, Config x d ∧ p=x+8+(x+8)+(x+3)) ↔ p=22 ∨ p=46 := by
  constructor
  · rintro ⟨x,d,⟨_,_,h1,h2⟩,hp⟩
    have hf : (x-1)*(x-9)=0 := by nlinarith
    rcases mul_eq_zero.mp hf with h | h
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl)
    · have hs : (Real.sqrt 17)^2=(17:ℝ) := Real.sq_sqrt (by norm_num)
      have hpos : 0<Real.sqrt 17 := Real.sqrt_pos.2 (by norm_num)
      refine ⟨1, Real.sqrt 17, ?_, by norm_num⟩
      unfold Config
      refine ⟨by norm_num,hpos,by nlinarith,by nlinarith⟩
    · refine ⟨9,15,?_,by norm_num⟩
      norm_num [Config]
#print axioms possible_perimeters
end LeanMathProofs.Range0051_0100.N0051
