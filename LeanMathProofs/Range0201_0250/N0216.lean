import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/- Source: https://www.ejpam.com/ejpam/article/download/3019/541#page=2
Mutlu–Gürdal bipolar metric B0–B3 on two nonempty sets.
Derive the ordinary triangle through any central point, and restriction to the overlap.
-/
namespace LeanMathProofs.Range0201_0250.N0216
structure BP (α : Type) where
  L : α→Prop
  R : α→Prop
  d : α→α→ℝ
  leftNonempty : ∃ x,L x
  rightNonempty : ∃ x,R x
  nonneg : ∀ x y,L x→R y→0≤d x y
  separation : ∀ x y,L x→R y→(d x y=0↔x=y)
  symm : ∀ x y,L x→R x→L y→R y→d x y=d y x
  rect : ∀ x₁ x₂ y₁ y₂,L x₁→L x₂→R y₁→R y₂→
     d x₁ y₂≤d x₁ y₁+d x₂ y₁+d x₂ y₂
theorem centralTriangle {α} (M : BP α) (x c y : α)
    (hx:M.L x) (hcL:M.L c) (hcR:M.R c) (hy:M.R y) :
    M.d x y≤M.d x c+M.d c y := by
  have h:=M.rect x c c y hx hcL hcR hy
  rw [(M.separation c c hcL hcR).mpr rfl,add_zero] at h
  exact h
def nDist (x y : Fin 3) : Nat := if x=y then 0 else 1
theorem nSep : ∀ x y : Fin 3,nDist x y=0↔x=y := by decide
theorem nSym : ∀ x y : Fin 3,nDist x y=nDist y x := by decide
theorem nRect : ∀ x₁ x₂ y₁ y₂ : Fin 3,nDist x₁ y₂≤nDist x₁ y₁+nDist x₂ y₁+nDist x₂ y₂ := by decide
def witness : BP (Fin 3) where
  L x := x≤1
  R x := 1≤x
  d x y := nDist x y
  leftNonempty := ⟨0,by decide⟩
  rightNonempty := ⟨2,by decide⟩
  nonneg := by intro x y _ _; exact Nat.cast_nonneg _
  separation := by intro x y _ _; exact_mod_cast nSep x y
  symm := by intro x y _ _ _ _; exact_mod_cast nSym x y
  rect := by intro x₁ x₂ y₁ y₂ _ _ _ _; exact_mod_cast nRect x₁ x₂ y₁ y₂
#print axioms centralTriangle
#print axioms witness
end LeanMathProofs.Range0201_0250.N0216
