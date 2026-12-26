import Lean
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
/-! Dickmann–Petrovich real semigroups, TS1–5 + RS0–8, reproduced
as Definitions 1.14–1.15 in Miraglia–Ribeiro,
https://www.ime.usp.br/~miraglia/textos/Miraglia-Ribeiro-BRS.pdf#page=5 .
Underlying ternary semigroup is binary product with cube identity,
not a ternary operation; includes zero and representation relation. -/
namespace Batch10.DickmannPetrovichRealSemigroup
def Dt {A : Type} (m : A→A→A) (n : A) (D : A→A→A→Prop) (a b c : A) :=
  D a b c∧D (m n b) (m n a) c∧D (m n c) b (m n a)
structure RS (A : Type) where
  one : A
  zero : A
  negOne : A
  mul : A→A→A
  assoc : ∀ a b c,mul (mul a b) c=mul a (mul b c)
  comm : ∀ a b,mul a b=mul b a
  unit : ∀ a,mul one a=a
  cube : ∀ a,mul (mul a a) a=a
  negDistinct : negOne≠one
  negSquare : mul negOne negOne=one
  absorb : ∀ a,mul a zero=zero
  negFixed : ∀ a,a=mul negOne a→a=zero
  D : A→A→A→Prop
  swap : ∀ a b c,D a b c↔D a c b
  base : ∀ a b,D a a b
  scale : ∀ a b c d,D a b c→D (mul a d) (mul d b) (mul d c)
  strongAssoc : ∀ a b c d e,Dt mul negOne D a b c→Dt mul negOne D c d e→
    ∃ x,Dt mul negOne D x b d ∧ Dt mul negOne D a x e
  weaken : ∀ e a b c d,D e (mul (mul c c) a) (mul (mul d d) b)→D e a b
  glue : ∀ a b c d e,mul a d=mul b d→mul a e=mul b e→D c d e→mul a c=mul b c
  transversal : ∀ a b c,D c a b→Dt mul negOne D c (mul (mul c c) a) (mul (mul c c) b)
  reduction : ∀ a b x,Dt mul negOne D x a (mul negOne b)→Dt mul negOne D x b (mul negOne a)→a=b
  square : ∀ a b c,D a b c→D (mul a a) (mul b b) (mul c c)
variable {A : Type} (G : RS A)
theorem zeroRepresented (a b : A) : G.D G.zero a b := by
  apply G.weaken G.zero a b G.zero G.zero
  have hz := G.base G.zero G.zero
  rw [G.absorb,G.comm (G.zero) a,G.absorb,G.comm (G.zero) b,G.absorb]
  exact hz
theorem supportBound (a b c d : A) (h : G.D d (G.mul c a) (G.mul c b)) :
    G.mul (G.mul c c) d=d := by
  have h1 : G.mul (G.mul c c) (G.mul c a)=G.mul G.one (G.mul c a) := by
    rw [← G.assoc,G.cube,G.unit]
  have h2 : G.mul (G.mul c c) (G.mul c b)=G.mul G.one (G.mul c b) := by
    rw [← G.assoc,G.cube,G.unit]
  exact (G.glue _ _ _ _ _ h1 h2 h).trans (G.unit d)
abbrev prod (x y : Fin 3) : Fin 3 := x*y
set_option synthInstance.maxSize 10000
set_option maxRecDepth 2000
abbrev rep (a b c : Fin 3) := a=0∨a=b∨a=c
def model : RS (Fin 3) where
  one:=1
  zero:=0
  negOne:=2
  mul:=prod
  assoc:=by decide
  comm:=by decide
  unit:=by decide
  cube:=by decide
  negDistinct:=by decide
  negSquare:=by decide
  absorb:=by decide
  negFixed:=by decide
  D:=rep
  swap:=by decide
  base:=by decide
  scale:=by decide
  strongAssoc:=by unfold Dt; decide
  weaken:=by decide
  glue:=by decide
  transversal:=by unfold Dt; decide
  reduction:=by unfold Dt; decide
  square:=by decide
#print axioms zeroRepresented
#print axioms supportBound
#print axioms model
end Batch10.DickmannPetrovichRealSemigroup
