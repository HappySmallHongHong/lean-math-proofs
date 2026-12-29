import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-! Destercke–Burger, Toward an Axiomatic Definition of Conflict Between
Belief Functions, IEEE Trans Cybern43 (2013), DOI10.1109/TSMCB.2012.2212703,
Properties3–7, independent-source weak consistency. Binary frame,
normalized mass a,b on the singleton propositions and u on their union.
Imprecision specializes to decreasing each singleton mass, refinement
within this fixed frame is a relabeling. We establish exact extremes and
why the conflict axioms exclude metric distances. This is not a general
frame or dependent-source conflict analysis. -/
namespace LeanMathProofs.Range0901_0950.N0940
structure Mass where
  a : ℝ
  b : ℝ
  a0 : 0≤a
  b0 : 0≤b
  total : a+b≤1

def vacuous : Mass := ⟨0,0,by norm_num,by norm_num,by norm_num⟩
def left : Mass := ⟨1,0,by norm_num,by norm_num,by norm_num⟩
def right : Mass := ⟨0,1,by norm_num,by norm_num,by norm_num⟩
def swap (x : Mass) : Mass := ⟨x.b,x.a,x.b0,x.a0,by linarith [x.total]⟩
def nonConflict (x y : Mass) : Prop := (x.a=0 ∨ y.b=0) ∧ (x.b=0 ∨ y.a=0)
def totalConflict (x y : Mass) : Prop := (x.a=1 ∧ y.b=1) ∨ (x.b=1 ∧ y.a=1)

structure Conflict where
  c : Mass→Mass→ℝ
  range : ∀ x y, 0≤c x y ∧ c x y≤1
  zeroIff : ∀ x y, c x y=0 ↔ nonConflict x y
  oneIff : ∀ x y, c x y=1 ↔ totalConflict x y
  symm : ∀ x y, c x y=c y x
  imprecision : ∀ x y z, y.a≤x.a→y.b≤x.b→c y z≤c x z
  ignorance : ∀ x, c x vacuous=0
  relabel : ∀ x y, c (swap x) (swap y)=c x y

def cross (x y : Mass) : ℝ := x.a*y.b+x.b*y.a

theorem crossRange (x y : Mass) : 0≤cross x y ∧ cross x y≤1 := by
  have h1 : 0≤x.a*y.a+x.b*y.b := add_nonneg (mul_nonneg x.a0 y.a0) (mul_nonneg x.b0 y.b0)
  have h2 := mul_le_mul x.total y.total (add_nonneg y.a0 y.b0) (by norm_num : (0:ℝ)≤1)
  exact ⟨add_nonneg (mul_nonneg x.a0 y.b0) (mul_nonneg x.b0 y.a0),by unfold cross; nlinarith⟩

theorem zeroCharacter (x y : Mass) : cross x y=0 ↔ nonConflict x y := by
  have h1 := mul_nonneg x.a0 y.b0
  have h2 := mul_nonneg x.b0 y.a0
  constructor
  · intro h
    exact ⟨mul_eq_zero.mp (by unfold cross at h; linarith),mul_eq_zero.mp (by unfold cross at h; linarith)⟩
  · rintro ⟨h,h'⟩
    unfold cross
    rw [mul_eq_zero.mpr h,mul_eq_zero.mpr h',add_zero]

theorem oneCharacter (x y : Mass) : cross x y=1 ↔ totalConflict x y := by
  constructor
  · intro h
    have hh : x.a*y.a+x.b*y.b=0 := by
      unfold cross at h
      have H := mul_le_mul x.total y.total (add_nonneg y.a0 y.b0) (by norm_num : (0:ℝ)≤1)
      linarith [mul_nonneg x.a0 y.a0,mul_nonneg x.b0 y.b0,show (x.a+x.b)*(y.a+y.b)=x.a*y.a+x.a*y.b+x.b*y.a+x.b*y.b by ring]
    have h1 : x.a*y.a=0 := by nlinarith [mul_nonneg x.a0 y.a0,mul_nonneg x.b0 y.b0]
    have h2 : x.b*y.b=0 := by nlinarith [mul_nonneg x.a0 y.a0,mul_nonneg x.b0 y.b0]
    rcases mul_eq_zero.mp h1 with ha|ha <;> rcases mul_eq_zero.mp h2 with hb|hb
    · simp [cross,ha,hb] at h
    · have hxy : x.b*y.a=1 := by simpa [cross,ha,hb] using h
      have xb : x.b≤1 := by linarith [x.total,x.a0]
      have ya : y.a≤1 := by linarith [y.total,y.b0]
      exact Or.inr ⟨by nlinarith [mul_le_mul_of_nonneg_left ya x.b0],by nlinarith [mul_le_mul_of_nonneg_right xb y.a0]⟩
    · have hxy : x.a*y.b=1 := by simpa [cross,ha,hb] using h
      have xa : x.a≤1 := by linarith [x.total,x.b0]
      have yb : y.b≤1 := by linarith [y.total,y.a0]
      exact Or.inl ⟨by nlinarith [mul_le_mul_of_nonneg_left yb x.a0],by nlinarith [mul_le_mul_of_nonneg_right xa y.b0]⟩
    · simp [cross,ha,hb] at h
  · rintro (⟨ha,hb⟩|⟨ha,hb⟩)
    · have hx : x.b=0 := by linarith [x.total,x.b0]
      have hy : y.a=0 := by linarith [y.total,y.a0]
      simp [cross,ha,hb,hx,hy]
    · have hx : x.a=0 := by linarith [x.total,x.a0]
      have hy : y.b=0 := by linarith [y.total,y.b0]
      simp [cross,ha,hb,hx,hy]

def model : Conflict where
  c := cross
  range := crossRange
  zeroIff := zeroCharacter
  oneIff := oneCharacter
  symm := by intro x y; unfold cross; ring
  imprecision := by intro x y z ha hb; exact add_le_add (mul_le_mul_of_nonneg_right ha z.b0) (mul_le_mul_of_nonneg_right hb z.a0)
  ignorance := by intro x; simp [cross,vacuous]
  relabel := by intro x y; simp [cross,swap]; ring

noncomputable def fair : Mass := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num⟩
theorem selfConflict (C : Conflict) : 0<C.c fair fair := by
  have h := (C.range fair fair).1
  by_contra! hn
  have hz := (C.zeroIff fair fair).1 (le_antisymm hn h)
  norm_num [nonConflict,fair] at hz

theorem concrete : model.c fair fair=1/2 := by norm_num [model,cross,fair]

#print axioms crossRange
#print axioms zeroCharacter
#print axioms oneCharacter
#print axioms model
#print axioms selfConflict
#print axioms concrete
end LeanMathProofs.Range0901_0950.N0940
