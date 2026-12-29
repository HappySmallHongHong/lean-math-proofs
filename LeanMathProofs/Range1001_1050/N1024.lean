import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
/-! Mason's reflexive ring property, as stated by Zhao–Zhu–Gu in
Reflexive rings and their extensions, DOI 10.2478/s12175-013-0106-5:
aRb=0 implies bRa=0. We prove the semiprime implication, equivalence
with reversibility on semicommutative rings, and direct product closure. -/
namespace LeanMathProofs.Range1001_1050.N1024
def Laws (R : Type*) [Ring R] : Prop :=
  ∀ a b : R, (∀ r : R, a*r*b=0) → ∀ r : R, b*r*a=0
theorem semiprimeModel {R : Type*} [Ring R]
    (sp : ∀ x : R, (∀ r : R, x*r*x=0) → x=0) : Laws R := by
  intro a b hab r
  apply sp
  intro s
  calc
    (b*r*a)*s*(b*r*a)=b*r*(a*s*b)*r*a:=by noncomm_ring
    _=0:=by rw [hab,mul_zero,zero_mul,zero_mul]
theorem reversibleIff {R : Type*} [Ring R]
    (sc : ∀ a b : R,a*b=0 → ∀ r : R,a*r*b=0) :
    Laws R ↔ ∀ a b : R,a*b=0→b*a=0 := by
  constructor
  · intro h a b hab
    simpa using h a b (sc a b hab) 1
  · intro h a b hab r
    have h0 : a*b=0 := by simpa using hab 1
    exact sc b a (h a b h0) r
theorem productModel {R S : Type*} [Ring R] [Ring S] (hR : Laws R) (hS : Laws S) :
    Laws (R×S) := by
  intro a b hab r
  apply Prod.ext
  · apply hR a.1 b.1 _ r.1
    intro t
    exact congrArg Prod.fst (hab (t,0))
  · apply hS a.2 b.2 _ r.2
    intro t
    exact congrArg Prod.snd (hab (0,t))
theorem commutativeModel {R : Type*} [CommRing R] : Laws R := by
  intro a b hab r
  calc
    b*r*a=a*r*b:=by ring
    _=0:=hab r
theorem model : Laws (ZMod 4 × ZMod 3) := productModel commutativeModel commutativeModel
#print axioms semiprimeModel
#print axioms reversibleIff
#print axioms productModel
#print axioms model
end LeanMathProofs.Range1001_1050.N1024
