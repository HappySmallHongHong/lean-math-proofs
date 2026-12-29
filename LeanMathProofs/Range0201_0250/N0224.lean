import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/- Source: https://www.sciencedirect.com/science/article/pii/S0022247X05002337 (Example 1) (Huang–Zhang cone metric).
Cone metric over the fixed positive quadrant cone of R². Prove sum
scalarization obeys ordinary metric laws and has an explicit model.
-/
namespace LeanMathProofs.Range0201_0250.N0224
def le (x y : ℝ×ℝ) := x.1≤y.1 ∧ x.2≤y.2
def plus (x y : ℝ×ℝ) : ℝ×ℝ := (x.1+y.1,x.2+y.2)
structure CM (α : Type) where
  d : α→α→ℝ×ℝ
  pos : ∀ x y, le (0,0) (d x y)
  sep : ∀ x y,d x y=(0,0)↔x=y
  symm : ∀ x y,d x y=d y x
  tri : ∀ x y z,le (d x z) (plus (d x y) (d y z))
def scalar {α} (M : CM α) (x y : α) := (M.d x y).1+(M.d x y).2
theorem scalarNonneg {α} (M : CM α) (x y : α) : 0≤scalar M x y := by
  unfold scalar; have h:=M.pos x y; exact add_nonneg h.1 h.2
theorem scalarSep {α} (M : CM α) (x y : α) : scalar M x y=0↔x=y := by
  constructor
  · intro h
    have hp := M.pos x y
    change 0≤(M.d x y).1 ∧ 0≤(M.d x y).2 at hp
    unfold scalar at h
    apply (M.sep x y).mp
    apply Prod.ext
    · change (M.d x y).1=0; linarith [hp.1,hp.2]
    · change (M.d x y).2=0; linarith [hp.1,hp.2]
  · intro h; unfold scalar; rw [(M.sep x y).mpr h]; norm_num
theorem scalarSymm {α} (M : CM α) (x y : α) : scalar M x y=scalar M y x := by
  unfold scalar; rw [M.symm x y]
theorem scalarTri {α} (M : CM α) (x y z : α) :
    scalar M x z≤scalar M x y+scalar M y z := by
  unfold scalar
  have h:=M.tri x y z
  change (M.d x z).1≤(M.d x y).1+(M.d y z).1 ∧ (M.d x z).2≤(M.d x y).2+(M.d y z).2 at h
  linarith [h.1,h.2]
def val (x y : Bool) : ℝ := if x=y then 0 else 1
def witness : CM Bool where
  d x y := (val x y,2*val x y)
  pos := by intro x y; cases x <;> cases y <;> norm_num [le,val]
  sep := by intro x y; cases x <;> cases y <;> norm_num [val]
  symm := by intro x y; cases x <;> cases y <;> norm_num [val]
  tri := by intro x y z; cases x <;> cases y <;> cases z <;> norm_num [le,plus,val]
#print axioms scalarNonneg
#print axioms scalarSep
#print axioms scalarSymm
#print axioms scalarTri
#print axioms witness
end LeanMathProofs.Range0201_0250.N0224
