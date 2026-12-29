import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Euclid 2016 Q8(a)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2016/2016EuclidContest.html
Normalize A=(0,0), E=(20,0), F=(u,v), C=(20,w) with v>0 by reflection.
The line EC is perpendicular to AE (so C is on x=20).
The line FC is perpendicular to AF. |AF|=32 and cosine EAF=1/3 give
u²+v²=1024, 20u=640/3. Since E,F are on sides of the parallelogram,
AECF is the union of triangles AEC and AFC; compute their absolute
determinant areas. Configurations with E/F at a vertex are allowed
whenever all the stated perpendicularities still make sense.
-/
namespace LeanMathProofs.Range0151_0200.N0171
def Config (u v w : ℝ) : Prop :=
  0<v ∧ u^2+v^2=32^2 ∧ 20*u=640/3 ∧ u*(20-u)+v*(w-v)=0
noncomputable def Area (u v w : ℝ) : ℝ := (|20*w|+|20*v-w*u|)/2

theorem exact_area (u v w : ℝ) (h : Config u v w) :
    Area u v w=302*Real.sqrt 2 := by
  rcases h with ⟨hv,hlen,hcos,hdot⟩
  have hu : u=32/3 := by linarith
  have h2 : (Real.sqrt (2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hs : 0<Real.sqrt (2:ℝ) := Real.sqrt_pos.2 (by norm_num)
  rw [hu] at hlen hdot
  have hf : (v-64*Real.sqrt 2/3)*(v+64*Real.sqrt 2/3)=0 := by
    nlinarith only [hlen,h2]
  have hv' : v=64*Real.sqrt 2/3 := by
    rcases mul_eq_zero.mp hf with h | h <;> linarith
  have hw : w=19*Real.sqrt 2 := by
    have hprod : v*(w-19*Real.sqrt 2)=0 := by
      rw [hv'] at hdot ⊢
      nlinarith only [h2,hdot]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (ne_of_gt hv))
  rw [hu,hv',hw]
  unfold Area
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by linarith : 0≤20*(64*Real.sqrt 2/3)-19*Real.sqrt 2*(32/3))]
  ring

theorem attainable : Config (32/3) (64*Real.sqrt 2/3) (19*Real.sqrt 2) := by
  have h2 : (Real.sqrt (2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  refine ⟨by positivity,?_,by norm_num,?_⟩ <;> nlinarith only [h2]
#print axioms exact_area
#print axioms attainable
end LeanMathProofs.Range0151_0200.N0171
