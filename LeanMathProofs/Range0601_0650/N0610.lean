import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-! Oriented bondles, "Coloring Invariant for Topological Circuits in Folded
Linear Chains", Symmetry 13(6),919 (2021), Defs. 2–3, Examples 1–2.
https://www.mdpi.com/2073-8994/13/6/919
This also checks the published Example 1 claim and a corrected sufficient
condition, and checks the necessity issue in Example 2 for the trivial quandle.
-/
namespace LeanMathProofs.Range0601_0650.N0610
structure Bondle (X : Type*) where
  op : X → X → X
  inv : X → X → X
  r1 : X → X → X
  r2 : X → X → X
  r3 : X → X → X
  idem : ∀ x, op x x = x
  rightInv : ∀ x y, op (inv x y) y = x
  leftInv : ∀ x y, inv (op x y) y = x
  distrib : ∀ x y z, op (op x y) z = op (op x z) (op y z)
  s1 : ∀ a b c, op (r1 (inv a b) c) b = r1 a (op c b)
  s2 : ∀ a b c, r2 (inv a b) c = inv (r2 a (op c b)) b
  s3 : ∀ a b c, op (inv b (r1 a c)) a = inv (op b (r2 a c)) c
  s4 : ∀ a b, r2 a b = r1 b (op a b)
  s5 : ∀ a b, op (r1 a b) (r2 a b) = r2 b (op a b)
  b6 : ∀ x y z, r3 y (inv x z) = inv (r3 (op y z) x) z
  b7 : ∀ x y z, r3 x (op y z) = op (r3 (inv x z) y) z
  b8 : ∀ x y z, op (inv z (r3 x y)) x = op (inv z y) (r3 y x)
  b9 : ∀ x y, inv (r3 x y) y = r3 (inv x (r3 y x)) y

theorem equivariant (B : Bondle X) (x y z : X) :
    B.op (B.r1 x y) z = B.r1 (B.op x z) (B.op y z) ∧
    B.op (B.r2 x y) z = B.r2 (B.op x z) (B.op y z) := by
  constructor
  · simpa only [B.leftInv] using B.s1 (B.op x z) z y
  · have h := congrArg (fun t => B.op t z) (B.s2 (B.op x z) z y)
    simpa only [B.leftInv, B.rightInv] using h

def ex1Q (x y : ZMod 5) := 2*x+(1-2)*y
def ex1Qi (x y : ZMod 5) := 3*x+(1-3)*y
def ex1R (x y : ZMod 5) := 0*x+0*y

theorem example1Fails : ex1Q (ex1R (ex1Qi 0 1) 0) 1 ≠ ex1R 0 (ex1Q 0 1) := by decide

-- Repair: for any field, beta+gamma=1 is sufficient (R3=x).
noncomputable def repaired {K : Type*} [Field K] (a b : K) (ha : a ≠ 0) : Bondle K where
  op x y := a*x+(1-a)*y
  inv x y := a⁻¹*x+(1-a⁻¹)*y
  r1 x y := b*x+(1-b)*y
  r2 x y := a*(1-b)*x+(1-a*(1-b))*y
  r3 x _ := x
  idem := by intro x; ring
  rightInv := by intro x y; field_simp [ha]; ring
  leftInv := by intro x y; field_simp [ha]; ring
  distrib := by intro x y z; ring
  s1 := by intro x y z; field_simp [ha]; ring
  s2 := by intro x y z; field_simp [ha]; ring
  s3 := by intro x y z; field_simp [ha]; ring
  s4 := by intro x y; ring
  s5 := by intro x y; ring
  b6 := by intro x y z; field_simp [ha]; ring
  b7 := by intro x y z; field_simp [ha]; ring
  b8 := by intro x y z; field_simp [ha]; ring
  b9 := by intros; rfl

-- Example 2 includes a=1. On a trivial quandle R3 is unrestricted.
def trivialWithBond (f : X → X → X) : Bondle X where
  op := fun x _ => x
  inv := fun x _ => x
  r1 := fun x _ => x
  r2 := fun _ y => y
  r3 := f
  idem := by intros; rfl
  rightInv := by intros; rfl
  leftInv := by intros; rfl
  distrib := by intros; rfl
  s1 := by intros; rfl
  s2 := by intros; rfl
  s3 := by intros; rfl
  s4 := by intros; rfl
  s5 := by intros; rfl
  b6 := by intros; rfl
  b7 := by intros; rfl
  b8 := by intros; rfl
  b9 := by intros; rfl

def example2Model : Bondle (ZMod 5) :=
  trivialWithBond (fun x y => 2*x+(1-2)*y)

theorem example2Fails : (2 : ZMod 5)*(2-1) ≠ 0 := by decide

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
noncomputable def model : Bondle (ZMod 5) := repaired (2 : ZMod 5) 3 (by decide)
theorem actualNontrivial : model.op 0 1 ≠ 0 := by
  change (2 : ZMod 5)*0+(1-2)*1 ≠ 0
  decide
#print axioms equivariant
#print axioms example1Fails
#print axioms repaired
#print axioms trivialWithBond
#print axioms example2Model
#print axioms example2Fails
#print axioms model
#print axioms actualNontrivial
end LeanMathProofs.Range0601_0650.N0610
