import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
/-! Square-root-of-inversion quasi-MV algebras, Paoli–Ledda–Giuntini–Freytes
(2009), Def.5, Def.17 and standard square example:
https://rml.tcs.uj.edu.pl/rml-44/04-paoli.pdf#page=10
The seven qMV laws use neg = sq composed twice; SQ2, SQ3 concern the added gate.
-/
namespace LeanMathProofs.Range0651_0700.N0673
structure SQ (A : Type*) where
  op : A → A → A
  sq : A → A
  zero : A
  one : A
  center : A
  a1 : ∀ x y z, op x (op y z) = op (op x z) y
  a2 : ∀ x, sq (sq (sq (sq x))) = x
  a3 : ∀ x, op x one = one
  a4 : ∀ x y, op (sq (sq (op (sq (sq x)) y))) y =
    op (sq (sq (op (sq (sq y)) x))) x
  a5 : ∀ x, sq (sq (op x zero)) = op (sq (sq x)) zero
  a6 : ∀ x y, op (op x y) zero = op x y
  a7 : sq (sq zero) = one
  sq2 : sq center = center
  sq3 : ∀ a b, op (sq (op a b)) zero = center

theorem neutralCollapse (S : SQ A) (h : ∀ a, S.op a S.zero = a) (a : A) :
    a = S.center := by
  have hs := S.sq3 a S.zero
  rw [h,h] at hs
  have h2 := congrArg S.sq hs
  rw [S.sq2] at h2
  have h3 := congrArg S.sq (congrArg S.sq h2)
  simpa only [S.a2,S.sq2] using h3

abbrev X := Fin 3 × Fin 3
def op3 (x y : X) : X := (⟨min 2 (x.1.val+y.1.val), by omega⟩,1)
def square (x : X) : X := (x.2,2-x.1)
def model : SQ X where
  op := op3
  sq := square
  zero := (0,1)
  one := (2,1)
  center := (1,1)
  a1 := by decide
  a2 := by decide
  a3 := by decide
  a4 := by decide
  a5 := by decide
  a6 := by decide
  a7 := by decide
  sq2 := by decide
  sq3 := by decide
theorem notMV : model.op (0,0) model.zero ≠ (0,0) := by decide
#print axioms neutralCollapse
#print axioms model
#print axioms notMV
end LeanMathProofs.Range0651_0700.N0673
