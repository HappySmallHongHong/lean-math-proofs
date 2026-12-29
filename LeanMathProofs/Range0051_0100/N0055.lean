import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
/-!
# Euclid 2024 Q10(b): balancing pairs
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2024/2024EuclidContest.html
A=(-1,0), B=(0,4), C=(1,0), S=(s,0), T=(-t,0), P=(p,4p+4),
Q=(q,4-4q), X=(u,v). The area of ABC is 4. The three area equalities
below encode the four equal pieces: APS and TQC each consist of two
pieces, each of area 1, and the lower central triangle STX is one piece.
The two collinearity equations specify the intersection of SP and TQ.
-/
namespace LeanMathProofs.Range0051_0100.N0055
def Config (s t p q u v : ℝ) : Prop :=
  0 < s ∧ s ≤ 1 ∧ 0 < t ∧ t ≤ 1 ∧ -1 < p ∧ p < 0 ∧
  0 < q ∧ q < 1 ∧ 0 < v ∧
  (s+1)*(4*p+4)/2 = 2 ∧ (t+1)*(4-4*q)/2 = 2 ∧
  (s+t)*v/2 = 1 ∧ (u-s)*(4*p+4) = v*(p-s) ∧
  (u+t)*(4-4*q) = v*(q+t)
theorem balancing_equation (s t p q u v : ℝ) (h : Config s t p q u v) :
    s^2+t^2 = -4*s*t+2*s+2*t := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_,ha,hb,hc,hp,hq⟩
  have hpa : (s+1)*(p+1)=1 := by nlinarith
  have hqa : (t+1)*(1-q)=1 := by nlinarith
  have ep : 4*(u-s) = -v*(s^2+2*s) := by
    linear_combination (s+1)*hp - (4*(u-s)-v)*hpa
  have eq : 4*(u+t) = v*(t^2+2*t) := by
    linear_combination (t+1)*hq - (4*(u+t)+v)*hqa
  have he : 4*(s+t)=v*(s^2+t^2+2*s+2*t) := by
    linear_combination eq-ep
  have hv : v*(s+t)=2 := by nlinarith
  have hh : 4*(s+t)^2=2*(s^2+t^2+2*s+2*t) := by
    linear_combination (s+t)*he + (s^2+t^2+2*s+2*t)*hv
  nlinarith
theorem balancing_pair_exists : ∃ s t p q u v : ℝ, Config s t p q u v := by
  refine ⟨2/3,2/3,-2/5,2/5,0,3/2,?_⟩
  norm_num [Config]
#print axioms balancing_equation
#print axioms balancing_pair_exists
end LeanMathProofs.Range0051_0100.N0055
