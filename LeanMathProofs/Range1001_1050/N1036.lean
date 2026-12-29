import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
/- Wang–Sun–Xia, MIA29 (2026), Lemma 2 p205 Eq(1),
 doi:10.7153/mia-2026-29-12. Signed norm-square sum over all sign vectors.
 List recursion enumerates the two options y_j and -z_j at each position.
 cross is the ordered off-diagonal sum of inner products. -/
namespace LeanMathProofs.Range1001_1050.N1036
open scoped RealInnerProductSpace
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def aggregate (x:E) : List (E×E) → ℝ
  | [] => ‖x‖^2
  | (y,z)::l => aggregate (x+y) l+aggregate (x-z) l
noncomputable def normsum : List (E×E)→ℝ
  | [] => 0
  | (y,z)::l => ‖y‖^2+‖z‖^2+normsum l
def delta : List (E×E)→E
  | [] => 0
  | (y,z)::l => y-z+delta l
noncomputable def cross : List (E×E)→ℝ
  | [] => 0
  | (y,z)::l => 2*(inner (𝕜:=ℝ) (y-z) (delta l))+cross l
theorem solution (l:List (E×E)) (x:E) :
    aggregate x l=(2:ℝ)^l.length*(‖x‖^2+normsum l/2+(inner (𝕜:=ℝ) x (delta l))+cross l/4) := by
  induction l generalizing x with
  | nil => simp [aggregate,normsum,delta,cross]
  | cons p l ih =>
    obtain ⟨y,z⟩:=p
    simp only [aggregate,ih,normsum,delta,cross,List.length_cons]
    have Hp : ‖x+y‖^2=‖x‖^2+2*inner (𝕜:=ℝ) x y+‖y‖^2:=norm_add_sq_real x y
    have Hm : ‖x-z‖^2=‖x‖^2-2*inner (𝕜:=ℝ) x z+‖z‖^2:=norm_sub_sq_real x z
    rw [Hp,Hm,pow_succ (2:ℝ) l.length]
    simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right]
    ring
#print axioms solution
end LeanMathProofs.Range1001_1050.N1036
