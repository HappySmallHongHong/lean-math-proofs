import Lean
/-! Smith, Ternary quasigroups and the modular group,
https://jdhsmith.math.iastate.edu/math/TQMG.pdf . A ternary operation
with unique solutions in each input place. Derived pairwise translations
are bijective.
-/
namespace LeanMathProofs.Range0351_0400.N0379
structure TQ (A : Type) where
  nonempty : Nonempty A
  op : A → A → A → A
  solve1 : ∀ b c d, ∃ x, op x b c = d ∧ ∀ y, op y b c = d → y = x
  solve2 : ∀ a c d, ∃ x, op a x c = d ∧ ∀ y, op a y c = d → y = x
  solve3 : ∀ a b d, ∃ x, op a b x = d ∧ ∀ y, op a b y = d → y = x

variable {A : Type} (Q : TQ A)
theorem cancellationMiddle (a b x y : A) (h : Q.op a x b = Q.op a y b) : x = y := by
  obtain ⟨w,_,hw⟩ := Q.solve2 a b (Q.op a x b)
  exact (hw x rfl).trans (hw y h.symm).symm

theorem translationMiddleBijective (a b : A) :
    (∀ x y, Q.op a x b = Q.op a y b → x=y) ∧
    (∀ d, ∃ x, Q.op a x b = d) := by
  exact ⟨cancellationMiddle Q a b,fun d => by obtain ⟨x,h,_⟩ := Q.solve2 a b d; exact ⟨x,h⟩⟩

def model : TQ Bool where
  nonempty := ⟨false⟩
  op := fun a b c => Bool.xor a (Bool.xor b c)
  solve1 := by decide
  solve2 := by decide
  solve3 := by decide

#print axioms cancellationMiddle
#print axioms translationMiddleBijective
#print axioms model
end LeanMathProofs.Range0351_0400.N0379
