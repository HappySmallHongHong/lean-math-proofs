import Lean
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
/-! Suppes, finite equal-interval measurement structures, Definition 6,
https://suppescorpus.stanford.edu/sites/g/files/sbiybj32751/files/media/file/finite_equal-interval_measurement_structures_118.pdf#page=9 .
Ternary midpoint relation with directional weak order; not arbitrary betweenness.
Extend midpoint relation along equal-length chains. -/
namespace LeanMathProofs.Range0501_0550.N0501
abbrev strict {A : Type} (R : A→A→Prop) (a b : A) := ¬ R b a
abbrev eqv {A : Type} (R : A→A→Prop) (a b : A) := R a b ∧ R b a
abbrev adj {A : Type} (R : A→A→Prop) (a b : A) :=
 strict R a b ∧ ∀ c, strict R a c→eqv R b c ∨ strict R b c
structure BS (A : Type) where
  inhabited : Nonempty A
  finite : ∃ l : List A, ∀ x,x∈l
  R : A→A→Prop
  B : A→A→A→Prop
  total : ∀ a b, R a b ∨ R b a
  trans : ∀ a b c,R a b→R b c→R a c
  rightUnique : ∀ a b c d,B a b c→B a b d→eqv R c d
  leftUnique : ∀ a b c d,B a b c→B d b c→eqv R a d
  order : ∀ a b c,B a b c→strict R a b∧strict R b c
  localMid : ∀ a b c,adj R a b→adj R b c→B a b c
  extend : ∀ a b c a' c',B a b c→adj R a' a→adj R c c'→B a' b c'
inductive Chain {A : Type} (R : A→A→Prop) : Nat→A→A→Prop where
  | one {a b}:adj R a b→Chain R 1 a b
  | step {n a b c}:adj R a b→Chain R n b c→Chain R (n+1) a c
variable {A : Type} (S : BS A)
theorem twoStepMid (a b c x y : A) (h1 : adj S.R a x) (h2 : adj S.R x b)
    (h3 : adj S.R b y) (h4 : adj S.R y c) : S.B a b c :=
 S.extend x b y a c (S.localMid x b y h2 h3) h1 h4
theorem strictEndpoints (a b c : A) (h : S.B a b c) : strict S.R a c := by
 intro hca
 have h1 := (S.order a b c h).1
 have h2 := (S.order a b c h).2
 have hab : S.R a b := by rcases S.total a b with t|t; exact t; contradiction
 exact h2 (S.trans c a b hca hab)
abbrev R (a b : Fin 5) := a.val≥b.val
abbrev B (a b c : Fin 5) := a.val>b.val ∧ b.val>c.val ∧ 2*b.val=a.val+c.val
def model : BS (Fin 5) where
  inhabited := ⟨0⟩
  finite := ⟨[0,1,2,3,4],by decide⟩
  R := R
  B := B
  total := by decide
  trans := by decide
  rightUnique := by decide
  leftUnique := by decide
  order := by decide
  localMid := by decide
  extend := by
    intro a b c a' c' h h1 h2
    have hh : ∀ x y : Fin 5, adj R x y → x.val=y.val+1 := by decide
    have h3:=hh a' a h1
    have h4:=hh c c' h2
    obtain ⟨h5,h6,h7⟩:=h
    exact ⟨by omega,by omega,by omega⟩
#print axioms twoStepMid
#print axioms strictEndpoints
#print axioms model
end LeanMathProofs.Range0501_0550.N0501
