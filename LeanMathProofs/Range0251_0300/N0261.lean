import Lean
/- Source: https://arxiv.org/pdf/1008.1974#page=2
Pseudo-effect algebra axioms (i)–(iv), without commutativity.
Show right/left complements invert one another and 0 is two-sided neutral.
-/
namespace LeanMathProofs.Range0251_0300.N0261
structure PE (α : Type) where
  add : α→α→Option α
  zero : α
  one : α
  r : α→α
  l : α→α
  assoc : ∀ a b c, (add a b).bind (fun t=>add t c) = (add b c).bind (add a)
  rLaw : ∀ a, add a (r a)=some one
  lLaw : ∀ a, add (l a) a=some one
  rUnique : ∀ a d, add a d=some one → d=r a
  lUnique : ∀ a d, add d a=some one → d=l a
  swapExists : ∀ a b c, add a b=some c → ∃ d e, add d a=some c ∧ add b e=some c
  noExtraL : ∀ a c, add one a=some c → a=zero
  noExtraR : ∀ a c, add a one=some c → a=zero
theorem inverseComplements {α} (E : PE α) (a : α) :
    E.l (E.r a)=a ∧ E.r (E.l a)=a :=
  ⟨(E.lUnique (E.r a) a (E.rLaw a)).symm,(E.rUnique (E.l a) a (E.lLaw a)).symm⟩
theorem oneComplements {α} (E : PE α) : E.r E.one=E.zero ∧ E.l E.one=E.zero :=
  ⟨E.noExtraL _ _ (E.rLaw E.one), E.noExtraR _ _ (E.lLaw E.one)⟩
theorem zeroRight {α} (E : PE α) (a : α) : E.add a E.zero=some a := by
  have h := E.assoc (E.l a) a E.zero
  rw [E.lLaw] at h
  have hz := E.rLaw E.one
  rw [(oneComplements E).1] at hz
  change E.add E.one E.zero = (E.add a E.zero).bind (E.add (E.l a)) at h
  rw [hz] at h
  cases hs : E.add a E.zero with
  | none => simp [hs] at h
  | some c =>
    simp only [hs,Option.bind_some] at h
    have hc := E.rUnique (E.l a) c h.symm
    rw [(inverseComplements E a).2] at hc
    rw [hc]
theorem zeroLeft {α} (E : PE α) (a : α) : E.add E.zero a=some a := by
  have h := E.assoc E.zero a (E.r a)
  rw [E.rLaw] at h
  have hz := E.lLaw E.one
  rw [(oneComplements E).2] at hz
  change (E.add E.zero a).bind (fun t => E.add t (E.r a)) = E.add E.zero E.one at h
  rw [hz] at h
  cases hs : E.add E.zero a with
  | none => simp [hs] at h
  | some c =>
    simp only [hs,Option.bind_some] at h
    have hc := E.lUnique (E.r a) c h
    rw [(inverseComplements E a).1] at hc
    rw [hc]
def badd (a b : Bool) : Option Bool := if a && b then none else some (a || b)
def witness : PE Bool where
  add := badd
  zero := false
  one := true
  r := Bool.not
  l := Bool.not
  assoc := by decide
  rLaw := by decide
  lLaw := by decide
  rUnique := by decide
  lUnique := by decide
  swapExists := by decide
  noExtraL := by decide
  noExtraR := by decide
#print axioms inverseComplements
#print axioms oneComplements
#print axioms zeroRight
#print axioms zeroLeft
#print axioms witness
end LeanMathProofs.Range0251_0300.N0261
