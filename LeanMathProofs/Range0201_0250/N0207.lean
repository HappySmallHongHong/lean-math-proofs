import Lean
/- Source: https://www.degruyterbrill.com/document/doi/10.2478/s12175-007-0003-x/pdf?licenseType=open-access#page=2
Walendziak BF algebra B1, B2 and BF. Derive involution of zero-translation
and symmetric zero relation. Exhibit a BF algebra which is not a BG algebra
(and hence not a B-algebra), showing the distinction from prior B studies.
-/
namespace LeanMathProofs.Range0201_0250.N0207
structure BF (α : Type) where
  op : α→α→α
  zero : α
  self : ∀ x,op x x=zero
  right : ∀ x,op x zero=x
  bf : ∀ x y,op zero (op x y)=op y x
theorem zeroInv {α} (A : BF α) (x : α) : A.op A.zero (A.op A.zero x)=x :=
  (A.bf A.zero x).trans (A.right x)
theorem zeroSymm {α} (A : BF α) (x y : α) :
    A.op x y=A.zero ↔ A.op y x=A.zero := by
  constructor
  · intro h; have hh:=A.bf x y; rw [h,A.self] at hh; exact hh.symm
  · intro h; have hh:=A.bf y x; rw [h,A.self] at hh; exact hh.symm
def f (x y : Fin 3) : Fin 3 :=
  if x=y then 0 else if y=0 then x else if x=0 then y else 0
def witness : BF (Fin 3) where
  op := f
  zero := 0
  self := by decide
  right := by decide
  bf := by decide
theorem notBG : witness.op (witness.op 1 2) (witness.op witness.zero 2)≠1 := by decide
#print axioms zeroInv
#print axioms zeroSymm
#print axioms witness
#print axioms notBG
end LeanMathProofs.Range0201_0250.N0207
