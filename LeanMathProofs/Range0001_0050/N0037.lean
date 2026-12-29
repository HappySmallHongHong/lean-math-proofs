import Lean
set_option autoImplicit false
/-!
# Finite abstract convex geometry (Edelman–Jamison)
Source: https://www.researchgate.net/profile/Paul-Edelman/publication/225269790_The_theory_of_convex_geometries/links/54eb2a300cf2f7aa4d5a6ff5/The-theory-of-convex-geometries.pdf
Closure laws, empty closure, and anti-exchange are structural assumptions.
Two different external points cannot generate the same one-point extension.
-/
namespace LeanMathProofs.Range0001_0050.N0037
def Sub {α : Type} (A B : α → Prop) := ∀ x, A x → B x
def insert {α : Type} (x : α) (A : α → Prop) := fun y => y = x ∨ A y

structure Geometry (α : Type) where
  ground : List α
  exhaustive : ∀ x, x ∈ ground
  close : (α → Prop) → α → Prop
  extensive : ∀ A, Sub A (close A)
  monotone : ∀ A B, Sub A B → Sub (close A) (close B)
  idem : ∀ A, close (close A) = close A
  empty : close (fun _ => False) = fun _ => False
  anti_exchange : ∀ A x y, close A = A → x ≠ y → (¬ A x) → (¬ A y) →
    close (insert x A) y → ¬ close (insert y A) x

theorem extension_injective {α : Type} (G : Geometry α) (A : α → Prop)
    (hclosed : G.close A = A) (x y : α) (hx : ¬ A x) (hy : ¬ A y)
    (h : G.close (insert x A) = G.close (insert y A)) : x = y := by
  classical
  apply Classical.byContradiction
  intro hn
  have hy' := G.extensive (insert y A) y (Or.inl rfl)
  rw [← h] at hy'
  have hx' := G.extensive (insert x A) x (Or.inl rfl)
  rw [h] at hx'
  exact G.anti_exchange A x y hclosed hn hx hy hy' hx'

def identityModel : Geometry Bool where
  ground := [false,true]
  exhaustive := by intro x; cases x <;> simp
  close := id
  extensive := by intro A x h; exact h
  monotone := by intro A B h; exact h
  idem := by intro A; rfl
  empty := rfl
  anti_exchange := by
    intro A x y _ hxy _ hy h
    rcases h with h | h
    · exact False.elim (hxy h.symm)
    · exact False.elim (hy h)

#print axioms extension_injective
#print axioms identityModel
end LeanMathProofs.Range0001_0050.N0037
