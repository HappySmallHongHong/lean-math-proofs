import Lean
/- Source: https://pisrt.org/psr-press/journals/oms/01-vol-4-2020-issue-1/on-a-generalization-of-ku-algebras-pseudo-ku-algebras/
Five pseudo-KU axioms (Definition 4); prove reflexivity, transitivity, antitone operations and mixed exchange.
-/
namespace LeanMathProofs.Range0151_0200.N0189
structure PKU (α : Type) where
  d : α → α → α
  s : α → α → α
  z : α
  le : α → α → Prop
  law : ∀ x y w, le (d y x) (s (d x w) (d y w)) ∧ le (s y x) (d (s x w) (s y w))
  zeroD : ∀ x, d z x = x
  zeroS : ∀ x, s z x = x
  top : ∀ x, le x z
  anti : ∀ x y, le x y → le y x → x=y
  iffD : ∀ x y, le x y ↔ d x y = z
  iffS : ∀ x y, le x y ↔ s x y = z
theorem eqZero {α} (A : PKU α) (x : α) (h : A.le A.z x) : x=A.z :=
  A.anti x A.z (A.top x) h
theorem self {α} (A : PKU α) (x : α) : A.d x x = A.z ∧ A.s x x = A.z := by
  have h := A.law A.z A.z x
  simp only [A.zeroD,A.zeroS] at h
  exact ⟨eqZero A _ h.2,eqZero A _ h.1⟩
theorem trans {α} (A : PKU α) (x y w : α) (hxy : A.le x y) (hyw : A.le y w) :
    A.le x w := by
  have h := (A.law y x w).1
  rw [(A.iffD x y).mp hxy,(A.iffD y w).mp hyw,A.zeroS] at h
  exact (A.iffD x w).mpr (eqZero A _ h)
theorem antitone {α} (A : PKU α) (x y w : α) (h : A.le x y) :
    A.le (A.d y w) (A.d x w) ∧ A.le (A.s y w) (A.s x w) := by
  have h' := A.law y x w
  rw [(A.iffD x y).mp h,(A.iffS x y).mp h] at h'
  exact ⟨(A.iffS _ _).mpr (eqZero A _ h'.1),(A.iffD _ _).mpr (eqZero A _ h'.2)⟩
theorem mixedExchange {α} (A : PKU α) (x y w : α) :
    A.d x (A.s y w) = A.s y (A.d x w) := by
  apply A.anti
  · have h₁ := (A.law (A.s y w) x w).1
    have h₂ := (A.law y A.z w).2
    simp only [A.zeroD,A.zeroS] at h₂
    exact trans A _ _ _ h₁ (antitone A y _ (A.d x w) h₂).2
  · have h₁ := (A.law (A.d x w) y w).2
    have h₂ := (A.law x A.z w).1
    simp only [A.zeroD,A.zeroS] at h₂
    exact trans A _ _ _ h₁ (antitone A x _ (A.s y w) h₂).1
def witness : PKU Bool where
  d x y := y && !x
  s x y := y && !x
  z := false
  le x y := ¬ y = true ∨ x = true
  law := by decide
  zeroD := by decide
  zeroS := by decide
  top := by decide
  anti := by decide
  iffD := by decide
  iffS := by decide
#print axioms self
#print axioms trans
#print axioms antitone
#print axioms mixedExchange
#print axioms witness
end LeanMathProofs.Range0151_0200.N0189
