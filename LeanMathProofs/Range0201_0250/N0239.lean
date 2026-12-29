import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
/-!
# Euclid 2017 Q8(b)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2017EuclidContest.html
Take the side-two squares ABCD and PNCD as A=(0,2,0), B=(2,2,0),
C=(2,0,0), D=(0,0,0), P=(0,0,2), N=(2,0,2).
M=(u,v,2), v>0, lies in a parallel plane on the same side as AB.
The requirements PM=MN and perpendicular vectors MP,MN give the
two squared-distance/dot-product equations below. The convex solid
splits along ABNP (plane y+z=2) into a triangular prism of volume 4
and a pyramid with base ABNP of area 2√8 and perpendicular height
v/√2; their interiors are disjoint. Hence the exact volume formula.
-/
namespace LeanMathProofs.Range0201_0250.N0239
def Config (u v : ℝ) : Prop :=
  0<v ∧ u^2+v^2=(2-u)^2+v^2 ∧ (-u)*(2-u)+v^2=0
noncomputable def Volume (v : ℝ) : ℝ := 4+(2*Real.sqrt 8)*(v/Real.sqrt 2)/3

theorem solid_volume (u v : ℝ) (h : Config u v) :
    u=1 ∧ v=1 ∧ Volume v=16/3 := by
  rcases h with ⟨hv,heq,hdot⟩
  have hu : u=1 := by nlinarith
  rw [hu] at hdot
  have hfactor : (v-1)*(v+1)=0 := by nlinarith
  have hv' : v=1 := by rcases mul_eq_zero.mp hfactor with h | h <;> linarith
  have hs : Real.sqrt (8:ℝ)=2*Real.sqrt 2 := by
    have h8 : (Real.sqrt (8:ℝ))^2=8 := Real.sq_sqrt (by norm_num)
    have h2 : (Real.sqrt (2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
    have hfac : (Real.sqrt 8-2*Real.sqrt 2)*(Real.sqrt 8+2*Real.sqrt 2)=0 := by
      nlinarith only [h8,h2]
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · linarith [Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2),Real.sqrt_nonneg (8:ℝ)]
  refine ⟨hu,hv',?_⟩
  rw [hv',Volume,hs]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)]
  ring

theorem attainable : Config 1 1 := by norm_num [Config]
#print axioms solid_volume
#print axioms attainable
end LeanMathProofs.Range0201_0250.N0239
