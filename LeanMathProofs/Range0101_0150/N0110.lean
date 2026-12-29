import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Euclid 2023 Q5(b)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2023/2023EuclidContest.html
For triangle PQR, sides PQ=a, QR=b, PR=21 and included angle 60°
give a²+b²-ab=441. In triangle STU, sides ST=a and TU=b, angle
at S is 30°, and sine of the angle at U is 4/5. The sine rule is
a/b=(4/5)/(1/2)=8/5, or 5a=8b. A coordinate witness below verifies
these are realizable nondegenerate triangles, not merely necessary equations.
-/
namespace LeanMathProofs.Range0101_0150.N0110
def SideConditions (a b : ℝ) : Prop :=
  0<a ∧ 0<b ∧ a^2+b^2-a*b=441 ∧ 5*a=8*b
theorem side_lengths (a b : ℝ) (h : SideConditions a b) : a=24 ∧ b=15 := by
  rcases h with ⟨ha,hb,hcos,hsin⟩
  have ha' : a=8*b/5 := by linarith
  rw [ha'] at hcos
  have hfactor : (b-15)*(b+15)=0 := by nlinarith
  have hb' : b=15 := by rcases mul_eq_zero.mp hfactor with h | h <;> linarith
  exact ⟨by linarith,hb'⟩

theorem conditions_attainable : SideConditions 24 15 := by norm_num [SideConditions]

-- Triangle PQR: Q=(0,0), P=(24,0), R=(15/2,15*√3/2).
-- Triangle STU: S=(0,0), T=(24,0), U=(√3*t,t), t=6√3+9/2.
-- The equations certify the two distances, included angle cosine, and
-- sine at U as the absolute determinant divided by |US|*|UT|.
theorem triangle_coordinates_exist :
    ∃ (x y : ℝ), 0<y ∧ x=Real.sqrt 3*y ∧
      (x-24)^2+y^2=15^2 ∧
      x^2+y^2=(2*y)^2 ∧
      24*y=(4/5)*(2*y)*15 := by
  have h3 : Real.sqrt (3:ℝ)^2=3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt (3:ℝ) := Real.sqrt_pos.2 (by norm_num)
  refine ⟨Real.sqrt 3*(6*Real.sqrt 3+9/2),6*Real.sqrt 3+9/2,by linarith,rfl,?_,?_,?_⟩
  · ring_nf
    nlinarith [congrArg (fun z : ℝ => z*Real.sqrt 3) h3,
      congrArg (fun z : ℝ => z*(Real.sqrt 3)^2) h3]
  · ring_nf
    nlinarith [congrArg (fun z : ℝ => z*Real.sqrt 3) h3,
      congrArg (fun z : ℝ => z*(Real.sqrt 3)^2) h3]
  · ring
#print axioms side_lengths
#print axioms conditions_attainable
#print axioms triangle_coordinates_exist
end LeanMathProofs.Range0101_0150.N0110
