import Mathlib.Data.Real.Basic
/-! Convex semilattices (Bonchi, Sokolova, Vignudelli), algebraic presentation
https://www.coalg.org/calco-mfps-2025/slides/1-Monday/2-Session1/3-AnaSokolova%2CHaraldWoracek.pdf#page=28 .
Convex addition for weights strictly between zero and one, with a
semilattice operation distributing over convex addition. Derived
monotonicity for the semilattice order.
-/
namespace LeanMathProofs.Range0351_0400.N0352
structure CS (A : Type) where
  nonempty : Nonempty A
  join : A → A → A
  add : ℝ → A → A → A
  jAssoc : ∀ x y z, join (join x y) z=join x (join y z)
  jComm : ∀ x y, join x y=join y x
  jIdem : ∀ x, join x x=x
  cAssoc : ∀ p q : ℝ, 0<p → p<1 → 0<q → q<1 → ∀ x y z,
    add q (add p x y) z = add (p*q) x (add (q*(1-p)/(1-p*q)) y z)
  cComm : ∀ p : ℝ, 0<p → p<1 → ∀ x y, add p x y=add (1-p) y x
  cIdem : ∀ p : ℝ, 0<p → p<1 → ∀ x, add p x x=x
  distrib : ∀ p : ℝ, 0<p → p<1 → ∀ x y z,
    add p (join x y) z=join (add p x z) (add p y z)

variable {A : Type} (C : CS A)
def le (x y : A) := C.join x y=y

theorem monoLeft (p : ℝ) (hp0 : 0<p) (hp1 : p<1) (x y z : A)
    (h : le C x y) : le C (C.add p x z) (C.add p y z) := by
  unfold le at *
  rw [← C.distrib p hp0 hp1,h]

theorem mixesBelowJoin (p : ℝ) (hp0 : 0<p) (hp1 : p<1) (x y : A) :
    le C (C.add p x y) (C.join x y) := by
  have hx : le C x (C.join x y) := by
    unfold le
    rw [← C.jAssoc,C.jIdem]
  have hy : le C y (C.join x y) := by
    unfold le
    rw [C.jComm x y,← C.jAssoc,C.jIdem]
  have h1 := monoLeft C p hp0 hp1 x (C.join x y) y hx
  have h2 := monoLeft C (1-p) (sub_pos.mpr hp1) (sub_lt_self _ hp0) y (C.join x y) (C.join x y) hy
  rw [C.cIdem _ (sub_pos.mpr hp1) (sub_lt_self _ hp0)] at h2
  rw [← C.cComm p hp0 hp1 (C.join x y) y] at h2
  unfold le at *
  calc
    C.join (C.add p x y) (C.join x y) =
        C.join (C.add p x y) (C.join (C.add p (C.join x y) y) (C.join x y)) := congrArg _ h2.symm
    _ = C.join (C.join (C.add p x y) (C.add p (C.join x y) y)) (C.join x y) := (C.jAssoc ..).symm
    _ = C.join x y := by rw [h1,h2]

def model : CS Bool where
  nonempty := ⟨false⟩
  join := Bool.or
  add := fun _ => Bool.or
  jAssoc := by decide
  jComm := by decide
  jIdem := by decide
  cAssoc := by intro p q _ _ _ _; decide
  cComm := by intro p _ _; decide
  cIdem := by intro p _ _; decide
  distrib := by intro p _ _; decide

#print axioms monoLeft
#print axioms mixesBelowJoin
#print axioms model
end LeanMathProofs.Range0351_0400.N0352
