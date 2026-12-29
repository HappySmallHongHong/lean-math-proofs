import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
/-! Near polygons, De Bruyn, "Recent results on near polygons: a survey",
https://cage.ugent.be/~fdc/contactforum/debruyn.pdf .
An incidence partial linear space is equipped with its graph distance:
the step axiom and adjacency characterize the distance as shortest paths.
The unique nearest line point forces every other point to lie exactly one
step farther. The concrete model is a 2×2 grid (a near quadrangle).
-/
namespace LeanMathProofs.Range0301_0350.N0303
structure Geometry (P L : Type) where
  nonemptyP : Nonempty P
  nonemptyL : Nonempty L
  inc : P → L → Prop
  atLeastTwo : ∀ l, ∃ p q, p ≠ q ∧ inc p l ∧ inc q l
  uniqueLine : ∀ p q l m, p ≠ q → inc p l → inc q l → inc p m → inc q m → l = m
  d : P → P → Nat
  sep : ∀ p q, d p q = 0 ↔ p = q
  symm : ∀ p q, d p q = d q p
  tri : ∀ p q r, d p r ≤ d p q + d q r
  adjacency : ∀ p q, d p q = 1 ↔ p ≠ q ∧ ∃ l, inc p l ∧ inc q l
  step : ∀ p q, p ≠ q → ∃ r, d p r = 1 ∧ d p q = d r q + 1
  nearest : ∀ p l, ∃ q, inc q l ∧ ∀ r, inc r l → r ≠ q → d p q < d p r

variable {P L : Type} (G : Geometry P L)
theorem projectionDistance (p q r : P) (l : L)
    (hq : G.inc q l) (hr : G.inc r l) (hne : r ≠ q)
    (hmin : ∀ s, G.inc s l → s ≠ q → G.d p q < G.d p s) :
    G.d p r = G.d p q + 1 := by
  have hqr : G.d q r = 1 := (G.adjacency q r).mpr ⟨Ne.symm hne,l,hq,hr⟩
  have ht := G.tri p q r
  have hm := hmin r hr hne
  omega

abbrev incGrid (p l : Fin 4) : Prop :=
  if l.val < 2 then p.val / 2 = l.val else p.val % 2 = l.val - 2
def dGrid (p q : Fin 4) : Nat :=
  (if p.val / 2 = q.val / 2 then 0 else 1) + (if p.val % 2 = q.val % 2 then 0 else 1)

def model : Geometry (Fin 4) (Fin 4) where
  nonemptyP := ⟨0⟩
  nonemptyL := ⟨0⟩
  inc := incGrid
  atLeastTwo := by decide
  uniqueLine := by decide
  d := dGrid
  sep := by decide
  symm := by decide
  tri := by decide
  adjacency := by decide
  step := by decide
  nearest := by decide

theorem diameterTwo : model.d 0 3 = 2 := by decide

#print axioms projectionDistance
#print axioms model
#print axioms diameterTwo
end LeanMathProofs.Range0301_0350.N0303
