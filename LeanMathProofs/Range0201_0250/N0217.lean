import Lean
/- Source: https://archive.illc.uva.nl/SYSMICS2019/uploaded_files/inlineitem/SYSMICS_2019_paper_3.pdf#page=2
Brouwer–Zadeh lattice: pseudo-Kleene lattice and Brouwer complement.
Derive triple Brouwer-complement equality; double Brouwer complement is idempotent.
-/
namespace LeanMathProofs.Range0201_0250.N0217
structure BZ (α : Type) where
  le : α→α→Prop
  zero : α
  one : α
  meet : α→α→α
  join : α→α→α
  k : α→α
  b : α→α
  refl : ∀ x, le x x
  trans : ∀ x y z, le x y → le y z → le x z
  anti : ∀ x y, le x y → le y x → x=y
  least : ∀ x, le zero x
  greatest : ∀ x, le x one
  meetLower : ∀ x y, le (meet x y) x ∧ le (meet x y) y
  meetGreatest : ∀ x y z, le z x → le z y → le z (meet x y)
  joinUpper : ∀ x y, le x (join x y) ∧ le y (join x y)
  joinLeast : ∀ x y z, le x z → le y z → le (join x y) z
  kInv : ∀ x, k (k x)=x
  kAnti : ∀ x y, le x y → le (k y) (k x)
  kleene : ∀ x y, le (meet x (k x)) (join y (k y))
  bDisj : ∀ x, meet x (b x)=zero
  bExt : ∀ x, le x (b (b x))
  bBridge : ∀ x, k (b x)=b (b x)
  bAnti : ∀ x y, le x y → le (b y) (b x)
theorem bTriple {α} (L : BZ α) (x : α) : L.b (L.b (L.b x))=L.b x :=
  L.anti _ _ (L.bAnti x (L.b (L.b x)) (L.bExt x)) (L.bExt (L.b x))
theorem bDoubleIdem {α} (L : BZ α) (x : α) :
    L.b (L.b (L.b (L.b x)))=L.b (L.b x) := congrArg L.b (bTriple L x)
def witness : BZ (Fin 3) where
  le := (·≤·)
  zero := 0
  one := 2
  meet x y := if x≤y then x else y
  join x y := if x≤y then y else x
  k x := 2-x
  b x := if x=0 then 2 else 0
  refl := by decide
  trans := by decide
  anti := by decide
  least := by decide
  greatest := by decide
  meetLower := by decide
  meetGreatest := by decide
  joinUpper := by decide
  joinLeast := by decide
  kInv := by decide
  kAnti := by decide
  kleene := by decide
  bDisj := by decide
  bExt := by decide
  bBridge := by decide
  bAnti := by decide
#print axioms bTriple
#print axioms bDoubleIdem
#print axioms witness
end LeanMathProofs.Range0201_0250.N0217
