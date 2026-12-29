import Lean
set_option autoImplicit false
/-!
# Foulis–Bennett effect algebra
Source: https://pmc.ncbi.nlm.nih.gov/articles/PMC4134886/
Option-valued partial addition makes definedness and partial associativity
explicit. A complement is stored with its existence and uniqueness proof.
Derive involution of complements and the neutral element identity 1⊕0=1.
-/
namespace LeanMathProofs.Range0001_0050.N0048
structure Effect (α : Type) where
  add : α → α → Option α
  zero : α
  one : α
  complement : α → α
  comm : ∀ a b, add a b = add b a
  assoc : ∀ a b c, (add a b).bind (fun u => add u c) =
    (add b c).bind (fun v => add a v)
  comp_exists : ∀ a, add a (complement a) = some one
  comp_unique : ∀ a b, add a b = some one → b = complement a
  no_one_sum : ∀ a b, add one a = some b → a = zero

theorem complement_involutive {α : Type} (E : Effect α) (a : α) :
    E.complement (E.complement a) = a := by
  have h := (E.comm (E.complement a) a).trans (E.comp_exists a)
  exact (E.comp_unique (E.complement a) a h).symm

theorem top_complement_zero {α : Type} (E : Effect α) : E.complement E.one = E.zero :=
  E.no_one_sum (E.complement E.one) E.one (E.comp_exists E.one)

theorem zero_add {α : Type} (E : Effect α) (a : α) : E.add a E.zero = some a := by
  have h : E.add E.one E.zero = some E.one := by
    rw [← top_complement_zero E]; exact E.comp_exists E.one
  have h5 : E.add (E.complement a) a = some E.one :=
    (E.comm _ _).trans (E.comp_exists a)
  have h4 := E.assoc (E.complement a) a E.zero
  rw [h5] at h4
  change E.add E.one E.zero = (E.add a E.zero).bind (fun v => E.add (E.complement a) v) at h4
  rw [h] at h4
  cases h6 : E.add a E.zero with
  | none => simp [h6] at h4
  | some z =>
      have hz : E.add (E.complement a) z = some E.one := by simpa [h6] using h4.symm
      have hz' := E.comp_unique (E.complement a) z hz
      rw [complement_involutive] at hz'
      rw [hz']

def badd (a b : Bool) : Option Bool :=
  if a && b then none else some (a || b)

def boolModel : Effect Bool where
  add := badd
  zero := false
  one := true
  complement := Bool.not
  comm := by intro a b; cases a <;> cases b <;> rfl
  assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  comp_exists := by intro a; cases a <;> rfl
  comp_unique := by intro a b h; cases a <;> cases b <;> simp_all [badd]
  no_one_sum := by intro a b h; cases a <;> cases b <;> simp_all [badd]

#print axioms complement_involutive
#print axioms top_complement_zero
#print axioms zero_add
#print axioms boolModel
end LeanMathProofs.Range0001_0050.N0048
