import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-!
# CSMC 2023 B2(c)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2023/2023CSMC.html
Integer lattice coordinates inside the given half-integer-bounded
rectangle are exactly x,y∈{1,...,99}. A point on y=mx+1 gives
integer k=y-1 with m=k/x. The first slope larger than 2/7 among
these points is 27/94, attained at (94,28). We prove no points
for all intervening real slopes and that every larger endpoint fails.
-/
namespace LeanMathProofs.Range0251_0300.N0278
def HasLatticePoint (m : ℝ) : Prop :=
  ∃ x y : ℤ, 1≤x ∧ x≤99 ∧ 1≤y ∧ y≤99 ∧ (y:ℝ)=m*(x:ℝ)+1
def Good (n : ℝ) : Prop :=
  ∀ m : ℝ, 2/7<m → m<n → ¬HasLatticePoint m

theorem no_points_in_gap : Good (27/94) := by
  intro m hm hm'
  rintro ⟨x,y,hx,hx',hy,hy',he⟩
  have hxr : (0:ℝ)<(x:ℝ) := by exact_mod_cast (show 0<x by omega)
  have hg1 := mul_lt_mul_of_pos_right hm hxr
  have hg2 := mul_lt_mul_of_pos_right hm' hxr
  have hr1 : 2*(x:ℝ)<7*((y:ℝ)-1) := by linarith
  have hr2 : 94*((y:ℝ)-1)<27*(x:ℝ) := by linarith
  have hi1 : 2*x<7*(y-1) := by exact_mod_cast hr1
  have hi2 : 94*(y-1)<27*x := by exact_mod_cast hr2
  omega

theorem maximum_endpoint :
    Good (27/94) ∧ ∀ n : ℝ, Good n → n≤27/94 := by
  refine ⟨no_points_in_gap,?_⟩
  intro n hn
  by_contra! hgt
  have hw : HasLatticePoint (27/94) := ⟨94,28,by norm_num,by norm_num,
    by norm_num,by norm_num,by norm_num⟩
  exact (hn (27/94) (by norm_num) hgt) hw
#print axioms no_points_in_gap
#print axioms maximum_endpoint
end LeanMathProofs.Range0251_0300.N0278
