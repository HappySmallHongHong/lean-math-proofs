import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-! Fishburn's skew-symmetric bilinear utility, three-outcome lotteries.
import Mathlib.Tactic.NormNum
Source: IJCAI 2015, Solving MDPs with Skew Symmetric Bilinear Utility Functions,
https://www.ijcai.org/Proceedings/15/Papers/282.pdf . We model the mixture
axiom in both variables through skew-symmetry; derive endpoint interpolation
and exhibit cyclic strict preference, preventing scalar utility representation. -/
namespace LeanMathProofs.Range0851_0900.N0893
structure Lottery where
  a : ℝ
  b : ℝ
  c : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  total : a+b+c=1

def mix (x y : Lottery) (t : ℝ) (ht : 0≤t) (ht' : t≤1) : Lottery where
  a := t*x.a+(1-t)*y.a
  b := t*x.b+(1-t)*y.b
  c := t*x.c+(1-t)*y.c
  ha := add_nonneg (mul_nonneg ht x.ha) (mul_nonneg (sub_nonneg.mpr ht') y.ha)
  hb := add_nonneg (mul_nonneg ht x.hb) (mul_nonneg (sub_nonneg.mpr ht') y.hb)
  hc := add_nonneg (mul_nonneg ht x.hc) (mul_nonneg (sub_nonneg.mpr ht') y.hc)
  total := by nlinarith [congrArg (t*·) x.total,congrArg ((1-t)*·) y.total]

structure SSB where
  score : Lottery → Lottery → ℝ
  skew : ∀ x y, score x y = -score y x
  affine : ∀ x y z t ht ht', score (mix x y t ht ht') z = t*score x z+(1-t)*score y z

theorem diagonal (S : SSB) (x : Lottery) : S.score x x=0 := by linarith [S.skew x x]

theorem affineRight (S : SSB) (x y z : Lottery) (t : ℝ) (ht : 0≤t) (ht' : t≤1) :
    S.score x (mix y z t ht ht') = t*S.score x y+(1-t)*S.score x z := by
  rw [S.skew x _,S.affine]
  rw [S.skew y x,S.skew z x]
  ring

theorem strictInterpolation (S : SSB) (x y : Lottery) (h : 0<S.score x y)
    (t : ℝ) (ht : 0<t) (ht' : t<1) :
    0<S.score x (mix x y t ht.le ht'.le) ∧
    0<S.score (mix x y t ht.le ht'.le) y := by
  rw [affineRight,S.affine,diagonal,diagonal, mul_zero, mul_zero,zero_add,add_zero]
  exact ⟨mul_pos (sub_pos.mpr ht') h,mul_pos ht h⟩

def cycle : SSB where
  score x y := x.a*y.b-x.b*y.a+x.b*y.c-x.c*y.b+x.c*y.a-x.a*y.c
  skew := by intros; ring
  affine := by intros; simp only [mix]; ring

def A : Lottery := ⟨1,0,0,by norm_num,by norm_num,by norm_num,by norm_num⟩
def B : Lottery := ⟨0,1,0,by norm_num,by norm_num,by norm_num,by norm_num⟩
def C : Lottery := ⟨0,0,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
noncomputable def uniform : Lottery := ⟨1/3,1/3,1/3,by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem uniformNeutral (x : Lottery) : cycle.score uniform x=0 := by
  simp only [cycle,uniform]; ring

theorem notScalar : ¬ ∃ u : Lottery → ℝ, ∀ x y, 0<cycle.score x y ↔ u y<u x := by
  rintro ⟨u,hu⟩
  have h1 := (hu A B).mp (by norm_num [cycle,A,B])
  have h2 := (hu B C).mp (by norm_num [cycle,B,C])
  have h3 := (hu C A).mp (by norm_num [cycle,C,A])
  linarith
#print axioms diagonal
#print axioms affineRight
#print axioms strictInterpolation
#print axioms cycle
#print axioms uniformNeutral
#print axioms notScalar
end LeanMathProofs.Range0851_0900.N0893
