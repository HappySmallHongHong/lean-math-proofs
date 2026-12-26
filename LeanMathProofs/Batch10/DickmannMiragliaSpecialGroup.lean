import Lean
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
/-! Dickmann–Miraglia reduced special group, SG0–SG6 and red.
Miraglia–Ribeiro, Definition 1.2,
https://www.ime.usp.br/~miraglia/textos/Miraglia-Ribeiro-BRS.pdf#page=2 .
The group exponent-two and binary isometry assumptions are local.
Representation of a binary form is characterized by its discriminant
and a normalized isometry. -/
namespace Batch10.DickmannMiragliaSpecialGroup
def iso3 {A : Type} (R : A→A→A→A→Prop) (a b c d e f : A) :=
  ∃ x y z,R a x d y ∧ R b c x z ∧ R e f y z
structure SG (A : Type) where
  one : A
  negOne : A
  mul : A→A→A
  oneMul : ∀ a,mul one a=a
  mulOne : ∀ a,mul a one=a
  assoc : ∀ a b c,mul (mul a b) c=mul a (mul b c)
  comm : ∀ a b,mul a b=mul b a
  square : ∀ a,mul a a=one
  negDistinct : negOne≠one
  R : A→A→A→A→Prop
  refl : ∀ a b,R a b a b
  sym : ∀ a b c d,R a b c d→R c d a b
  trans : ∀ a b c d e f,R a b c d→R c d e f→R a b e f
  swap : ∀ a b,R a b b a
  hyperbolic : ∀ a,R a (mul negOne a) one negOne
  disc : ∀ a b c d,R a b c d→mul a b=mul c d
  switch : ∀ a b c d,R a b c d→R a (mul negOne c) (mul negOne b) d
  scale : ∀ a b c d x,R a b c d→R (mul x a) (mul x b) (mul x c) (mul x d)
  trans3 : ∀ a b c d e f g h i,iso3 R a b c d e f→iso3 R d e f g h i→iso3 R a b c g h i
  red : ∀ a,R a a one one↔a=one
variable {A : Type} (S : SG A)
def represents (x a b : A) := ∃ y,S.R a b x y
theorem representedPartner (x a b : A) : represents S x a b ↔ S.R a b x (S.mul x (S.mul a b)) := by
  constructor
  · rintro ⟨y,h⟩
    have e:= S.disc a b x y h
    have ee : S.mul x (S.mul a b)=y := by rw [e,← S.assoc,S.square,S.oneMul]
    simpa [ee] using h
  · intro h; exact ⟨_,h⟩
theorem normalizeIsometry (a b c d : A) :
    S.R a b c d ↔ S.R S.one (S.mul a b) (S.mul a c) (S.mul a d) := by
  constructor
  · intro h; simpa [S.square] using S.scale a b c d a h
  · intro h
    have e := S.scale S.one (S.mul a b) (S.mul a c) (S.mul a d) a h
    simp only [S.mulOne,← S.assoc,S.square,S.oneMul] at e
    exact e
abbrev sign (a : Bool) : Nat := if a then 0 else 1
abbrev br (a b c d : Bool) := sign a+sign b=sign c+sign d
def model : SG Bool where
  one:=false
  negOne:=true
  mul:=Bool.xor
  oneMul:=by decide
  mulOne:=by decide
  assoc:=by decide
  comm:=by decide
  square:=by decide
  negDistinct:=by decide
  R:=br
  refl:=by decide
  sym:=by decide
  trans:=by decide
  swap:=by decide
  hyperbolic:=by decide
  disc:=by decide
  switch:=by decide
  scale:=by decide
  trans3:=by unfold iso3; decide
  red:=by decide
#print axioms representedPartner
#print axioms normalizeIsometry
#print axioms model
end Batch10.DickmannMiragliaSpecialGroup
