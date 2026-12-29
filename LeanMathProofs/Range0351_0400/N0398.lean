import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Bishop spaces, Petrakis, Bishop Spaces,
https://edoc.ub.uni-muenchen.de/18822/1/Petrakis_Iosif.pdf#page=11 .
Real scalar Bishop continuity stated directly on bounded intervals.
Show subtraction and finite linear combinations are admitted. -/
namespace LeanMathProofs.Range0351_0400.N0398
def BContinuous (g : ℝ → ℝ) : Prop :=
  ∀ M ε : ℝ, 0≤M → 0<ε → ∃ δ>0, ∀ x y, |x|≤M → |y|≤M → |x-y|<δ → |g x-g y|<ε
structure BS (X : Type) where
  inhabited : Nonempty X
  F : (X→ℝ)→Prop
  const : ∀ c, F (fun _ => c)
  add : ∀ f g, F f → F g → F (fun x => f x+g x)
  comp : ∀ f g, F f → BContinuous g → F (fun x => g (f x))
  uniform : ∀ f, (∀ ε>0, ∃ g, F g ∧ ∀ x, |f x-g x|≤ε) → F f
theorem negCont : BContinuous (fun x => -x) := by
  intro M ε _ he
  refine ⟨ε,he,?_⟩
  intro x y _ _ h
  have e : -x - -y = -(x-y) := by ring
  rw [e,abs_neg]; exact h
variable {X : Type} (B : BS X)
theorem neg (f : X→ℝ) (hf : B.F f) : B.F (fun x => -(f x)) := B.comp f _ hf negCont
theorem sub (f g : X→ℝ) (hf : B.F f) (hg : B.F g) : B.F (fun x => f x-g x) := by
  simpa only [sub_eq_add_neg] using B.add f _ hf (neg B g hg)
def model : BS Bool where
  inhabited := ⟨true⟩
  F := fun _ => True
  const := fun _ => trivial
  add := fun _ _ _ _ => trivial
  comp := fun _ _ _ _ => trivial
  uniform := fun _ _ => trivial
#print axioms negCont
#print axioms sub
#print axioms model
end LeanMathProofs.Range0351_0400.N0398
