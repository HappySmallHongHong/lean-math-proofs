import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.Abel
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
/-! Prażmowski–Żynel, Affine semipolar spaces, J. Geometry 110:37 (2019),
Def 2.1 (arXiv v1), alternation + bilinear η and affine atlas δ (C1–C3).
Semiform on W×V is η(u,v)−δ(w,z). -/
namespace LeanMathProofs.Range0951_1000.N0973
variable (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
structure Atlas where
  delta : W→W→W
  translate : ∀ x y v, delta (x+v) (y+v)=delta x y
  scale : ∀ a : K, ∀ x y, delta (a • x) (a • y)=a • delta x y
  chain : ∀ x y z, delta x y+delta y z=delta x z

variable {K V W}
theorem atlas_diag (D : Atlas K W) (x : W) : D.delta x x=0 := by
  have h := D.chain x x x
  exact add_left_cancel (by simpa using h : D.delta x x + D.delta x x = D.delta x x + 0)
theorem atlas_rep (D : Atlas K W) (x y : W) :
    D.delta x y = D.delta x 0-D.delta y 0 := by
  have h := D.chain x y 0
  exact eq_sub_of_add_eq h

def atlasLinear (D : Atlas K W) : W →ₗ[K] W where
  toFun x := D.delta x 0
  map_add' x y := by
    have h := D.translate x 0 y
    simp at h
    rw [← D.chain (x+y) y 0, h]
  map_smul' a x := by simpa using D.scale a x 0

theorem atlas_linear_rep (D : Atlas K W) (x y : W) :
    D.delta x y = atlasLinear D (x-y) := by
  rw [map_sub]
  exact atlas_rep D x y
structure IsAlternating (eta : V→V→W) : Prop where
  left_add : ∀ x y z, eta (x+y) z=eta x z+eta y z
  right_add : ∀ x y z, eta x (y+z)=eta x y+eta x z
  left_smul : ∀ a : K, ∀ x y, eta (a • x) y=a • eta x y
  right_smul : ∀ a : K, ∀ x y, eta x (a • y)=a • eta x y
  alt : ∀ x, eta x x=0

structure Semiform where
  char_ne_two : (2 : K) ≠ 0
  eta : V→V→W
  alt : IsAlternating (K:=K) eta
  atlas : Atlas K W
def rho (S : Semiform (K:=K) (V:=V) (W:=W)) (p q : W×V) : W :=
  S.eta p.2 q.2-S.atlas.delta p.1 q.1

theorem line_collinear (S : Semiform (K:=K) (V:=V) (W:=W)) (p q : W×V)
    (h : rho S p (p+q)=0) (a b : K) : rho S (p+a • q) (p+b • q)=0 := by
  have hanti : S.eta q.2 p.2 = - S.eta p.2 q.2 := by
    have hh := S.alt.alt (p.2+q.2)
    rw [S.alt.left_add, S.alt.right_add, S.alt.right_add, S.alt.alt, S.alt.alt] at hh
    simp at hh
    exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hh)
  have hd : S.atlas.delta (p.1+a • q.1) (p.1+b • q.1) =
      a • (atlasLinear S.atlas q.1) - b • (atlasLinear S.atlas q.1) := by
    rw [atlas_linear_rep]
    have he : p.1+a • q.1-(p.1+b • q.1)=a • q.1-b • q.1 := by abel
    rw [he,map_sub,map_smul,map_smul]
  have hp : S.eta p.2 q.2 = - atlasLinear S.atlas q.1 := by
    unfold rho at h
    change S.eta p.2 (p.2+q.2)-S.atlas.delta p.1 (p.1+q.1)=0 at h
    rw [S.alt.right_add,S.alt.alt,zero_add,atlas_linear_rep] at h
    have he : p.1-(p.1+q.1)= -q.1 := by abel
    rw [he,map_neg] at h
    exact sub_eq_zero.mp h
  unfold rho
  change S.eta (p.2+a • q.2) (p.2+b • q.2) -
      S.atlas.delta (p.1+a • q.1) (p.1+b • q.1)=0
  rw [hd,S.alt.left_add,S.alt.right_add,S.alt.right_add,S.alt.left_smul,S.alt.right_smul,
    S.alt.right_smul,S.alt.left_smul,S.alt.alt,S.alt.alt,hanti,hp]
  module

def ratAtlas : Atlas ℚ ℚ where
  delta x y := x-y
  translate := by intros; ring
  scale := by intros; simp [smul_eq_mul]; ring
  chain := by intros; ring
def ratEta (x y : ℚ×ℚ) : ℚ := x.1*y.2-x.2*y.1
def ratSemiform : Semiform (K:=ℚ) (V:=ℚ×ℚ) (W:=ℚ) where
  char_ne_two := by decide
  eta := ratEta
  alt := {
    left_add := by intros; simp [ratEta]; ring
    right_add := by intros; simp [ratEta]; ring
    left_smul := by intros; simp [ratEta,smul_eq_mul]; ring
    right_smul := by intros; simp [ratEta,smul_eq_mul]; ring
    alt := by intros; simp [ratEta]; ring }
  atlas := ratAtlas
theorem model_nonzero : rho ratSemiform (0,(1,0)) (0,(0,1))=1 := by norm_num [rho,ratSemiform,ratEta,ratAtlas]
theorem model_not_bilinear : rho ratSemiform (1,(0,0)) 0= -1 := by norm_num [rho,ratSemiform,ratEta,ratAtlas]
#print axioms atlas_linear_rep
#print axioms line_collinear
#print axioms ratSemiform
#print axioms model_nonzero
#print axioms model_not_bilinear
end LeanMathProofs.Range0951_1000.N0973
