import Mathlib.Data.Finset.Basic
/-! Labelled valuation algebras, Shenoy/Kohlas;
https://ipg.idsia.ch/preprints/zaffalon2020a.pdf#page=24 .
Finite variable sets; marginalization for subsets only. Combination can
be non-idempotent. Eliminate a factor before adding a local factor. -/
namespace LeanMathProofs.Range0401_0450.N0432
structure VA (X A : Type) [DecidableEq X] where
  dom : A→Finset X
  combine : A→A→A
  project : A→Finset X→A
  comm : ∀ p q, combine p q=combine q p
  assoc : ∀ p q r, combine (combine p q) r=combine p (combine q r)
  label : ∀ p q, dom (combine p q)=dom p∪dom q
  projLabel : ∀ p s, s⊆dom p→dom (project p s)=s
  identity : ∀ p, project p (dom p)=p
  trans : ∀ p s t, t⊆s → s⊆dom p → project (project p s) t=project p t
  localLaw : ∀ p q, project (combine p q) (dom p)=combine p (project q (dom p∩dom q))
  neutral : Finset X→A
  neutralLabel : ∀ s, dom (neutral s)=s
  neutralIdentity : ∀ p, combine p (neutral (dom p))=p
  neutralCombine : ∀ s t, combine (neutral s) (neutral t)=neutral (s∪t)
variable {X A : Type} [DecidableEq X] (V : VA X A)
theorem elimination (p q r : A) (h : V.dom p⊆V.dom q) :
    V.project (V.combine (V.combine p q) r) (V.dom q)=
      V.combine (V.combine p q) (V.project r (V.dom q∩V.dom r)) := by
  have e : V.dom (V.combine p q)=V.dom q := by rw [V.label,Finset.union_eq_right.mpr h]
  simpa only [e] using V.localLaw (V.combine p q) r
def model : VA Bool (Finset Bool × Nat) where
  dom := Prod.fst
  combine := fun p q => (p.1∪q.1,p.2+q.2)
  project := fun p s => (s,p.2)
  comm := by intro p q; simp [Finset.union_comm,Nat.add_comm]
  assoc := by intro p q r; simp [Finset.union_assoc,Nat.add_assoc]
  label := by intros; rfl
  projLabel := by intros; rfl
  identity := by intro p; cases p; rfl
  trans := by intros; rfl
  localLaw := by intro p q; apply Prod.ext
                 · simp
                 · rfl
  neutral := fun s => (s,0)
  neutralLabel := by intros; rfl
  neutralIdentity := by intro p; apply Prod.ext <;> simp
  neutralCombine := by intro s t; rfl
#print axioms elimination
#print axioms model
end LeanMathProofs.Range0401_0450.N0432
