import Lean
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
/-! Suppes, finite equal-interval measurement structures, Definition 9,
https://suppescorpus.stanford.edu/sites/g/files/sbiybj32751/files/media/file/finite_equal-interval_measurement_structures_118.pdf#page=12 .
Independent attribute comparisons on paired stimuli, adjacent tradeoffs.
Equal spacing law as immediate predecessors (J) per source discussion. -/
namespace LeanMathProofs.Range0501_0550.N0502
abbrev cmp1 {A B : Type} (R : A×B→A×B→Prop) (a b : A) := ∀ p,R (a,p) (b,p)
abbrev cmp2 {A B : Type} (R : A×B→A×B→Prop) (p q : B) := ∀ a,R (a,p) (a,q)
abbrev adj {X : Type} (R : X→X→Prop) (x y : X) :=
  ¬ R y x ∧ ∀ z, ¬ R z x→(R y z ∧ R z y)∨¬ R z y
structure CS (A B : Type) where
  inhabited1 : Nonempty A
  inhabited2 : Nonempty B
  finite1 : ∃ l : List A,∀ x,x∈l
  finite2 : ∃ l : List B,∀ x,x∈l
  R : A×B→A×B→Prop
  total : ∀ x y,R x y∨R y x
  trans : ∀ x y z,R x y→R y z→R x z
  independent1 : ∀ a b p q,R (a,p) (b,p)→R (a,q) (b,q)
  independent2 : ∀ a b p q,R (a,p) (a,q)→R (b,p) (b,q)
  trade : ∀ a b p q,adj (cmp1 R) a b→adj (cmp2 R) p q→R (a,q) (b,p) ∧ R (b,p) (a,q)
variable {A B : Type} (C : CS A B)
theorem componentTotal (a b : A) : cmp1 C.R a b∨cmp1 C.R b a := by
  obtain ⟨p⟩ := C.inhabited2
  rcases C.total (a,p) (b,p) with h|h
  · exact Or.inl (fun q=>C.independent1 a b p q h)
  · exact Or.inr (fun q=>C.independent1 b a p q h)
theorem strictCompensation (a b : A) (p q : B) (h : ¬ cmp1 C.R b a)
    (he : C.R (a,p) (b,q)∧C.R (b,q) (a,p)) : ¬ cmp2 C.R p q := by
  intro k
  apply h
  intro t
  have hb := C.trans (b,q) (a,p) (a,q) he.2 (k a)
  exact C.independent1 b a q t hb
abbrev R (x y : Fin 3×Fin 3) := x.1.val+x.2.val≥y.1.val+y.2.val
def model : CS (Fin 3) (Fin 3) where
  inhabited1:=⟨0⟩
  inhabited2:=⟨0⟩
  finite1:=⟨[0,1,2],by decide⟩
  finite2:=⟨[0,1,2],by decide⟩
  R:=R
  total:=by decide
  trans:=by decide
  independent1:=by decide
  independent2:=by decide
  trade:=by decide
#print axioms componentTotal
#print axioms strictCompensation
#print axioms model
end LeanMathProofs.Range0501_0550.N0502
