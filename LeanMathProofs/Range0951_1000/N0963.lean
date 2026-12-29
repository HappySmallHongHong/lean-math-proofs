import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
/-! Keeney, Multiplicative Utility Functions, Operations Research22 (1974),
and Keeney's IIASA exposition https://pure.iiasa.ac.at/id/eprint/440/1/RM-75-076.pdf#page=14 .
Two normalized attributes on [0,1], conditional utility curves are
positive affine transformations of their base utility curves. We prove
the normalized full two-attribute multilinear representation and identify
interaction by a four-corner difference; nonadditive model. -/
namespace LeanMathProofs.Range0951_1000.N0963

def Unit (x : ℝ) : Prop := 0≤x ∧ x≤1

structure MU where
  u : ℝ→ℝ→ℝ
  u00 : u 0 0=0
  u11 : u 1 1=1
  best10 : 0<u 1 0
  best01 : 0<u 0 1
  slopeLeft : ∀ y, Unit y → u 0 y<u 1 y
  slopeRight : ∀ x, Unit x → u x 0<u x 1
  leftInd : ∀ x y, Unit x→Unit y →
    u x y=u 0 y+(u 1 y-u 0 y)*(u x 0/u 1 0)
  rightInd : ∀ x y, Unit x→Unit y →
    u x y=u x 0+(u x 1-u x 0)*(u 0 y/u 0 1)

theorem representation (M : MU) (x y : ℝ) (hx : Unit x) (hy : Unit y) :
    M.u x y = M.u 1 0*(M.u x 0/M.u 1 0) +
      M.u 0 1*(M.u 0 y/M.u 0 1) +
      (1-M.u 1 0-M.u 0 1)*(M.u x 0/M.u 1 0)*(M.u 0 y/M.u 0 1) := by
  have h := M.leftInd x y hx hy
  have h' := M.rightInd 1 y (by norm_num [Unit]) hy
  rw [M.u11] at h'
  rw [h,h']
  field_simp [M.best10.ne',M.best01.ne']
  ring

theorem rectangleInteraction (M : MU) (x y : ℝ) (hx : Unit x) (hy : Unit y) :
    M.u x y-M.u x 0-M.u 0 y =
      (1-M.u 1 0-M.u 0 1)*(M.u x 0/M.u 1 0)*(M.u 0 y/M.u 0 1) := by
  rw [representation M x y hx hy]
  field_simp [M.best10.ne',M.best01.ne']
  ring

theorem additiveIff (M : MU) :
    (∀ x y, Unit x→Unit y→ M.u x y=M.u x 0+M.u 0 y) ↔ M.u 1 0+M.u 0 1=1 := by
  constructor
  · intro h
    have h' := h 1 1 (by norm_num [Unit]) (by norm_num [Unit])
    linarith [M.u11]
  · intro h x y hx hy
    have h' := rectangleInteraction M x y hx hy
    have hz : 1-M.u 1 0-M.u 0 1=0 := by linarith
    rw [hz,zero_mul,zero_mul] at h'
    linarith

noncomputable def model : MU where
  u x y := (x+y+x*y)/3
  u00 := by norm_num
  u11 := by norm_num
  best10 := by norm_num
  best01 := by norm_num
  slopeLeft := by intro y hy; linarith [hy.1]
  slopeRight := by intro x hx; linarith [hx.1]
  leftInd := by intros; ring
  rightInd := by intros; ring

theorem notAdditive : ¬ ∀ x y, Unit x→Unit y→ model.u x y=model.u x 0+model.u 0 y := by
  rw [additiveIff]; norm_num [model]

#print axioms representation
#print axioms rectangleInteraction
#print axioms additiveIff
#print axioms model
#print axioms notAdditive
end LeanMathProofs.Range0951_1000.N0963
