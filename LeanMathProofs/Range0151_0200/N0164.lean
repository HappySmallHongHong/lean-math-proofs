import Lean
/- Source: https://www.atlantis-press.com/article/2322.pdf and
https://www.cic.ipn.mx/~pescamilla/SistInt/PedryczandGomide2007.pdf#page=151
Finite-chain nullnorm, associative commutative monotone with absorbing element
and endpoint laws; prove mixed-quadrant saturation and absorbing uniqueness.
-/
namespace LeanMathProofs.Range0151_0200.N0164
structure NN (n : Nat) where
  F : Fin (n+1) → Fin (n+1) → Fin (n+1)
  e : Fin (n+1)
  comm : ∀ x y, F x y = F y x
  assoc : ∀ x y z, F (F x y) z = F x (F y z)
  mono : ∀ a b c d, a≤c → b≤d → F a b ≤ F c d
  absorb : ∀ x, F e x=e
  lower : ∀ x, x≤e → F x 0=x
  upper : ∀ x, e≤x → F x (Fin.last n)=x
theorem cross {n} (N : NN n) (x y : Fin (n+1)) (hx : x≤N.e) (hy : N.e≤y) :
    N.F x y = N.e := by
  have h₁ := N.mono x y N.e y hx (Fin.le_refl y)
  have h₂ := N.mono x N.e x y (Fin.le_refl x) hy
  rw [N.absorb] at h₁
  rw [N.comm x N.e,N.absorb] at h₂
  exact Fin.le_antisymm h₁ h₂
theorem uniqueAbsorber {n} (N : NN n) (a : Fin (n+1)) (h : ∀ x, N.F a x = a) : a=N.e :=
  (h N.e).symm.trans ((N.comm a N.e).trans (N.absorb a))
def f (x y : Fin 3) : Fin 3 :=
  if x=0 ∧ y=0 then 0 else if x=2 ∧ y=2 then 2 else 1
def witness : NN 2 where
  F := f
  e := 1
  comm := by decide
  assoc := by decide
  mono := by decide
  absorb := by decide
  lower := by decide
  upper := by decide
#print axioms cross
#print axioms uniqueAbsorber
#print axioms witness
end LeanMathProofs.Range0151_0200.N0164
