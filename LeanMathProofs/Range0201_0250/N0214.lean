import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/- Source: https://real.mtak.hu/111739/1/2871.pdf#page=1
Czerwik b-metric with coefficient s≥1. Derive the weighted 3-edge bound;
give finite b-metric violating ordinary triangle inequality.
-/
namespace LeanMathProofs.Range0201_0250.N0214
structure BM (α : Type) where
  d : α→α→ℝ
  s : ℝ
  sBound : 1≤s
  nonneg : ∀ x y,0≤d x y
  sep : ∀ x y,d x y=0↔x=y
  symm : ∀ x y,d x y=d y x
  tri : ∀ x y z,d x z≤s*(d x y+d y z)
theorem threeEdges {α} (M : BM α) (a b c e : α) :
    M.d a e ≤ M.s*M.d a b + M.s^2*(M.d b c+M.d c e) := by
  have h₁:=M.tri a b e
  have hs : 0≤M.s := by linarith [M.sBound]
  have h₂:=mul_le_mul_of_nonneg_left (M.tri b c e) hs
  nlinarith [h₁,h₂]
def nDist (x y : Fin 3) : Nat :=
  if x=y then 0 else if (x=0∧y=2)∨(x=2∧y=0) then 4 else 1
theorem natSep : ∀ x y : Fin 3, nDist x y=0↔x=y := by decide
theorem natSymm : ∀ x y : Fin 3,nDist x y=nDist y x := by decide
theorem natTri : ∀ x y z : Fin 3,nDist x z≤2*(nDist x y+nDist y z) := by decide
def witness : BM (Fin 3) where
  d x y := nDist x y
  s := 2
  sBound := by norm_num
  nonneg := by intro x y; exact Nat.cast_nonneg _
  sep := by intro x y; exact_mod_cast natSep x y
  symm := by intro x y; exact_mod_cast natSymm x y
  tri := by intro x y z; exact_mod_cast natTri x y z
theorem notMetric : witness.d 0 2 > witness.d 0 1 + witness.d 1 2 := by
  have h : nDist 0 2 > nDist 0 1+nDist 1 2 := by decide
  change (nDist 0 2:ℝ) > (nDist 0 1:ℝ)+(nDist 1 2:ℝ)
  exact_mod_cast h
#print axioms threeEdges
#print axioms witness
#print axioms notMetric
end LeanMathProofs.Range0201_0250.N0214
