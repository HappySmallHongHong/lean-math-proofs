import Mathlib.Data.Finset.Card
/-!
# Euclid 2025 Q6(a)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2025EuclidContest.html
Label the regular dodecagon vertices 0..11. For a positive clockwise
gap g<12, the smaller arc gap min(g,12-g) uniquely identifies the chord
length. Thus a triple in strictly increasing order forms an isosceles
triangle (including equilateral) precisely when two of its three
smaller arc gaps coincide. Increasing triples represent unordered
vertex sets bijectively.
-/
namespace LeanMathProofs.Range0101_0150.N0115
def chord (g : ℕ) : ℕ := min g (12-g)
def admissible (t : ℕ × ℕ × ℕ) : Bool :=
  let (a,b,c) := t
  let x := chord (b-a)
  let y := chord (c-b)
  let z := chord (c-a)
  decide (a<b ∧ b<c ∧ (x=y ∨ y=z ∨ z=x))
def triples : List (ℕ × ℕ × ℕ) :=
  (List.range 12).flatMap fun a =>
    (List.range 12).flatMap fun b =>
      (List.range 12).map fun c => (a,b,c)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem isosceles_count : (triples.filter admissible).length=52 := by decide
#print axioms isosceles_count
end LeanMathProofs.Range0101_0150.N0115
