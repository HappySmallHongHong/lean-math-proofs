import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
/-!
# CSMC 2024 A5
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2024CSMC.html
All interior angles of the convex hexagon are 120°. Take F=(0,0),
E=(6,0); in coordinates using vertical unit √3, D=(7,1), C=(6,2),
B=(0,2), A=(-1,1). The six diagonals AC, BD, CE, DF, EA, FB
are respectively 7y=x+8, 7y=14-x, x=6, 7y=x, 7y=6-x, x=0.
Adjacent intersections are the smaller hexagon. Its actual area is √3
times the scaled-coordinate shoelace area. Find n,t positive integers
with area √n/t and t smallest possible.
-/
namespace LeanMathProofs.Range0251_0300.N0279
def Config (px py qx qy rx ry sx sy tx ty ux uy : ℝ) : Prop :=
  7*py=px+8 ∧ 7*py=14-px ∧ 7*qy=14-qx ∧ qx=6 ∧
  rx=6 ∧ 7*ry=rx ∧ 7*sy=sx ∧ 7*sy=6-sx ∧
  7*ty=6-tx ∧ tx=0 ∧ ux=0 ∧ 7*uy=ux+8
noncomputable def area (px py qx qy rx ry sx sy tx ty ux uy : ℝ) : ℝ :=
    Real.sqrt 3*|px*qy-py*qx+qx*ry-qy*rx+rx*sy-ry*sx+
      sx*ty-sy*tx+tx*uy-ty*ux+ux*py-uy*px|/2

theorem inner_area (px py qx qy rx ry sx sy tx ty ux uy : ℝ)
    (h : Config px py qx qy rx ry sx sy tx ty ux uy) :
    area px py qx qy rx ry sx sy tx ty ux uy=30*Real.sqrt 3/7 := by
  rcases h with ⟨hp1,hp2,hq1,hq2,hr1,hr2,hs1,hs2,ht1,ht2,hu1,hu2⟩
  have hp : px=3 := by linarith
  have hp' : py=11/7 := by linarith
  have hq : qy=8/7 := by linarith
  have hr : ry=6/7 := by linarith
  have hs : sx=3 := by linarith
  have hs' : sy=3/7 := by linarith
  have ht : ty=6/7 := by linarith
  have hu : uy=8/7 := by linarith
  rw [hp,hp',hq2,hq,hr1,hr,hs,hs',ht2,ht,hu1,hu,area]
  norm_num
  rw [abs_of_pos (by norm_num : (0:ℝ)<60/7)]
  ring
theorem pair_exists : Real.sqrt (2700:ℝ)/7=30*Real.sqrt 3/7 := by
  have ha : (Real.sqrt (2700:ℝ))^2=2700 := Real.sq_sqrt (by norm_num)
  have hb : (Real.sqrt (3:ℝ))^2=3 := Real.sq_sqrt (by norm_num)
  have hf : (Real.sqrt 2700-30*Real.sqrt 3)*(Real.sqrt 2700+30*Real.sqrt 3)=0 := by
    nlinarith only [ha,hb]
  rcases mul_eq_zero.mp hf with h|h
  · linarith
  · linarith [Real.sqrt_pos.2 (by norm_num : (0:ℝ)<3),Real.sqrt_nonneg (2700:ℝ)]
theorem minimal_denominator (n t : ℕ) (ht : 0<t)
    (h : Real.sqrt (n:ℝ)/(t:ℝ)=30*Real.sqrt 3/7) :
    7≤t ∧ (t=7 → n=2700) := by
  have htr : (0:ℝ)<t := by exact_mod_cast ht
  have hs : (Real.sqrt (3:ℝ))^2=3 := Real.sq_sqrt (by norm_num)
  have hn : (Real.sqrt (n:ℝ))^2=n := Real.sq_sqrt (Nat.cast_nonneg n)
  have he := congrArg (fun q : ℝ => q^2) h
  dsimp only at he
  rw [div_pow,div_pow,mul_pow,hn,hs] at he
  field_simp [ne_of_gt htr] at he
  have he' : 49*(n:ℝ)=2700*(t:ℝ)^2 := by linarith
  have hNat : 49*n=2700*t^2 := by exact_mod_cast he'
  refine ⟨?_,?_⟩
  · by_contra! hlt
    interval_cases t <;> norm_num at hNat <;> omega
  · intro ht'
    rw [ht'] at hNat
    omega
#print axioms inner_area
#print axioms pair_exists
#print axioms minimal_denominator
end LeanMathProofs.Range0251_0300.N0279
