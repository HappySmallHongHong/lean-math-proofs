import Lean
/-! Transit functions, expansive/symmetric/idempotent axioms, Changat et al.,
https://www.opuscula.agh.edu.pl/vol43/3/art/opuscula_math_4317.pdf .
Their induced convexity is closed under arbitrary intersections
and directed unions (binary convexity).
-/
namespace LeanMathProofs.Range0351_0400.N0380
abbrev Pred (A : Type) := A → Prop
structure Transit (V : Type) where
  nonempty : Nonempty V
  R : V → V → Pred V
  endpoint : ∀ x y, R x y x
  symm : ∀ x y z, R x y z ↔ R y x z
  idem : ∀ x z, R x x z ↔ z=x

variable {V : Type} (T : Transit V)
def convex (S : Pred V) := ∀ x y z, S x → S y → T.R x y z → S z

theorem intersectionConvex {I : Type} (S : I → Pred V)
    (h : ∀ i, convex T (S i)) : convex T (fun x => ∀ i, S i x) := by
  intro x y z hx hy hxyz i
  exact h i x y z (hx i) (hy i) hxyz

theorem directedUnionConvex {I : Type} (S : I → Pred V)
    (h : ∀ i, convex T (S i))
    (hd : ∀ i j, ∃ k, (∀ x, S i x → S k x) ∧ ∀ x, S j x → S k x) :
    convex T (fun x => ∃ i, S i x) := by
  intro x y z hx hy hxyz
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  obtain ⟨k,hik,hjk⟩ := hd i j
  exact ⟨k,h k x y z (hik x hi) (hjk y hj) hxyz⟩

abbrev interval (x y z : Nat) := (x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x)
def model : Transit Nat where
  nonempty := ⟨0⟩
  R := interval
  endpoint := by intro x y; unfold interval; omega
  symm := by intro x y z; unfold interval; omega
  idem := by intro x z; unfold interval; omega

#print axioms intersectionConvex
#print axioms directedUnionConvex
#print axioms model
end LeanMathProofs.Range0351_0400.N0380
