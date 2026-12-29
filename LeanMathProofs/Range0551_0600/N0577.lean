import Mathlib.Data.Fin.Basic
/-! C-set (pointed state space with a C-algebra test action).
Panicker–Krishna–Bhaduri, Def. 2.1, Proposition 2.8:
https://www.iitg.ac.in/pbhaduri/papers/IJAC%202017.pdf#page=7
All eight conditional action laws are stated separately from the test algebra.
The conclusions use only these action laws, hence apply to all C-sets.
-/
namespace LeanMathProofs.Range0551_0600.N0577
structure TestLaws (T : Type*) (ng : T → T) (cj dj : T → T → T) (t f u : T) : Prop where
  inv : ∀ a, ng (ng a) = a
  demorgan : ∀ a b, ng (cj a b) = dj (ng a) (ng b)
  assoc : ∀ a b c, cj (cj a b) c = cj a (cj b c)
  dist : ∀ a b c, cj a (dj b c) = dj (cj a b) (cj a c)
  short : ∀ a b c, cj (dj a b) c = dj (cj a c) (cj (cj (ng a) b) c)
  absorb : ∀ a b, dj a (cj a b) = a
  commute : ∀ a b, dj (cj a b) (cj b a) = dj (cj b a) (cj a b)
  trueUnit : ∀ a, cj t a = a ∧ cj a t = a
  falseUnit : ∀ a, dj f a = a ∧ dj a f = a
  undefFixed : ng u = u
  undefUnique : ∀ a, ng a = a → a = u
  undefZero : ∀ a, cj u a = u ∧ dj u a = u
  falseZero : ∀ a, cj f a = f

structure CS (T S : Type*) (ng : T → T) (cj : T → T → T) (f u : T) where
  disj : T → T → T
  tru : T
  laws : TestLaws T ng cj disj tru f u
  bottom : S
  act : T → S → S → S
  unknown : ∀ x y, act u x y = bottom
  falseTest : ∀ x y, act f x y = y
  negation : ∀ a x y, act (ng a) x y = act a y x
  posRedundancy : ∀ a x y z, act a (act a x y) z = act a x z
  negRedundancy : ∀ a x y z, act a x (act a y z) = act a x z
  conjTest : ∀ a b x y, act (cj a b) x y = act a (act b x y) y
  interchange : ∀ a b x y z w, act a (act b x y) (act b z w) =
    act b (act a x z) (act a y w)
  compatibility : ∀ a b x y, act a x y = act a y y → act (cj a b) x y = act (cj a b) y y

theorem bottomStable (C : CS T S ng cj f u) (a : T) : C.act a C.bottom C.bottom = C.bottom := by
  have h := C.interchange a u C.bottom C.bottom C.bottom C.bottom
  simpa only [C.unknown] using h

theorem equalFirstBranch (C : CS T S ng cj f u) (a : T) {s t x y : S}
    (h : C.act a s x = C.act a t y) (z : S) : C.act a s z = C.act a t z := by
  calc
    _ = C.act a (C.act a s x) z := (C.posRedundancy _ _ _ _).symm
    _ = C.act a (C.act a t y) z := congrArg (fun v => C.act a v z) h
    _ = _ := C.posRedundancy _ _ _ _

inductive Test where | t | f | u
deriving DecidableEq
def neg : Test → Test | .t => .f | .f => .t | .u => .u
def conj : Test → Test → Test | .t, b => b | .f, _ => .f | .u, _ => .u
def disj : Test → Test → Test | .t, _ => .t | .f, b => b | .u, _ => .u
def testModel : TestLaws Test neg conj disj .t .f .u where
  inv := by intro a; cases a <;> rfl
  demorgan := by intro a b; cases a <;> cases b <;> rfl
  assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  dist := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  short := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  absorb := by intro a b; cases a <;> cases b <;> rfl
  commute := by intro a b; cases a <;> cases b <;> rfl
  trueUnit := by intro a; cases a <;> exact ⟨rfl,rfl⟩
  falseUnit := by intro a; cases a <;> exact ⟨rfl,rfl⟩
  undefFixed := rfl
  undefUnique := by intro a h; cases a <;> first | contradiction | rfl
  undefZero := by intro a; cases a <;> exact ⟨rfl,rfl⟩
  falseZero := by intro a; cases a <;> rfl
def action (bottom : S) : Test → S → S → S
  | .t, x, _ => x
  | .f, _, y => y
  | .u, _, _ => bottom

def model (bottom : S) : CS Test S neg conj .f .u where
  disj := disj
  tru := .t
  laws := testModel
  bottom := bottom
  act := action bottom
  unknown := by intros; rfl
  falseTest := by intros; rfl
  negation := by intro a x y; cases a <;> rfl
  posRedundancy := by intro a x y z; cases a <;> rfl
  negRedundancy := by intro a x y z; cases a <;> rfl
  conjTest := by intro a b x y; cases a <;> rfl
  interchange := by intro a b x y z w; cases a <;> cases b <;> rfl
  compatibility := by
    intro a b x y h
    cases a <;> cases b <;> simp [action,conj] at h ⊢; assumption

theorem branchesDiffer : (model false).act .t true false ≠ (model false).act .u true false := by decide
#print axioms bottomStable
#print axioms equalFirstBranch
#print axioms model
#print axioms branchesDiffer
end LeanMathProofs.Range0551_0600.N0577
