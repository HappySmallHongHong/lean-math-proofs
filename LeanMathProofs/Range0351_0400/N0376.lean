import Lean
/-! Kim, Roh and Yon, subtraction semigroups,
https://www.jams.or.jp/scm/contents/Vol-10-4/10-39.pdf#page=2 .
A subtraction algebra (no distinguished constant required) with an
associative multiplication distributing over subtraction on both sides.
The added multiplication is a genuinely interacting second operation.
-/
namespace LeanMathProofs.Range0351_0400.N0376
structure SS (A : Type) where
  nonempty : Nonempty A
  sub : A → A → A
  mul : A → A → A
  sa1 : ∀ x y, sub x (sub y x)=x
  sa2 : ∀ x y, sub x (sub x y)=sub y (sub y x)
  sa3 : ∀ x y z, sub (sub x y) z=sub (sub x z) y
  assoc : ∀ x y z, mul (mul x y) z=mul x (mul y z)
  leftDist : ∀ x y z, mul x (sub y z)=sub (mul x y) (mul x z)
  rightDist : ∀ x y z, mul (sub x y) z=sub (mul x z) (mul y z)

variable {A : Type} (S : SS A)
def meet (x y : A) := S.sub x (S.sub x y)
theorem meetComm (x y : A) : meet S x y=meet S y x := S.sa2 x y

theorem leftMeet (a x y : A) : S.mul a (meet S x y)=meet S (S.mul a x) (S.mul a y) := by
  unfold meet
  rw [S.leftDist,S.leftDist]

theorem rightMeet (a x y : A) : S.mul (meet S x y) a=meet S (S.mul x a) (S.mul y a) := by
  unfold meet
  rw [S.rightDist,S.rightDist]

def model : SS Bool where
  nonempty := ⟨false⟩
  sub := fun x y => x && !y
  mul := Bool.and
  sa1 := by decide
  sa2 := by decide
  sa3 := by decide
  assoc := by decide
  leftDist := by decide
  rightDist := by decide

#print axioms meetComm
#print axioms leftMeet
#print axioms rightMeet
#print axioms model
end LeanMathProofs.Range0351_0400.N0376
