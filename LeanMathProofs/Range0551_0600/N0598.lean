import Mathlib.Order.Lattice
import Mathlib.Data.Nat.Basic
/-! Flow algebras of Terepeta et al., Def. 3.1, §3.2:
https://backend.orbit.dtu.dk/ws/portalfiles/portal/68434163/phd307_Terepeta_M.pdf#page=30
A join semilattice with bottom, monoid product, and two monotonicity laws.
Not an idempotent semiring: strictness and distributivity need not hold.
-/
namespace LeanMathProofs.Range0551_0600.N0598
structure FA (A : Type*) [SemilatticeSup A]  where
  bottom : A
  bottom_le : ∀ a, bottom ≤ a
  prod : A → A → A
  unit : A
  assoc : ∀ x y z, prod (prod x y) z = prod x (prod y z)
  leftUnit : ∀ x, prod unit x = x
  rightUnit : ∀ x, prod x unit = x
  leftMono : ∀ x, Monotone (prod x)
  rightMono : ∀ x, Monotone (fun y => prod y x)

theorem weakDistributivity [SemilatticeSup A]  (F : FA A) (a b c : A) :
    F.prod a b ⊔ F.prod a c ≤ F.prod a (b ⊔ c) ∧
    F.prod b a ⊔ F.prod c a ≤ F.prod (b ⊔ c) a := by
  exact ⟨sup_le (F.leftMono a le_sup_left) (F.leftMono a le_sup_right),
    sup_le (F.rightMono a le_sup_left) (F.rightMono a le_sup_right)⟩

def model : FA Nat where
  bottom := 0
  bottom_le := Nat.zero_le
  prod := (· + ·)
  unit := 0
  assoc := Nat.add_assoc
  leftUnit := Nat.zero_add
  rightUnit := Nat.add_zero
  leftMono _ _ _ h := Nat.add_le_add_left h _
  rightMono _ _ _ h := Nat.add_le_add_right h _

theorem nonStrict : model.prod model.bottom 1 ≠ model.bottom := by decide
#print axioms weakDistributivity
#print axioms model
#print axioms nonStrict
end LeanMathProofs.Range0551_0600.N0598
