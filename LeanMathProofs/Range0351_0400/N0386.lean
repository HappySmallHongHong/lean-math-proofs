import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-! Asymmetric norm (Cobzaş), positive homogeneity, subadditivity, and
p(x)=p(-x)=0 iff x=0. Source:
https://www.mathnet.ru/links/cb556fb98d3ddcf0cffa90521c3f21b8/im9660_eng.pdf#page=2 .
Its symmetrization max(p(x),p(-x)) has ordinary norm laws.
-/
namespace LeanMathProofs.Range0351_0400.N0386
structure AN (V : Type) [AddCommGroup V] [Module ℝ V] where
  p : V→ℝ
  pos : ∀ x, 0≤p x
  sep : ∀ x, (p x=0 ∧ p (-x)=0) ↔ x=0
  hom : ∀ x (a:ℝ), 0≤a → p (a • x)=a*p x
  triangle : ∀ x y, p (x+y)≤p x+p y

variable {V : Type} [AddCommGroup V] [Module ℝ V] (P : AN V)
def sym (x : V) := max (P.p x) (P.p (-x))

theorem symZero (x : V) : sym P x=0 ↔ x=0 := by
  constructor
  · intro h
    apply (P.sep x).mp
    have h1 := le_max_left (P.p x) (P.p (-x))
    have h2 := le_max_right (P.p x) (P.p (-x))
    unfold sym at h
    rw [h] at h1 h2
    exact ⟨le_antisymm h1 (P.pos _),le_antisymm h2 (P.pos _)⟩
  · intro h
    obtain ⟨h1,h2⟩ := (P.sep x).mpr h
    simp [sym,h1,h2]

theorem symTriangle (x y : V) : sym P (x+y)≤sym P x+sym P y := by
  unfold sym
  apply max_le
  · exact (P.triangle x y).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · rw [neg_add]
    exact (P.triangle (-x) (-y)).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem symNeg (x : V) : sym P (-x)=sym P x := by simp [sym,max_comm]

noncomputable def model : AN ℝ where
  p := fun x => max x 0
  pos := fun _ => le_max_right _ _
  sep := by
    intro x
    constructor
    · rintro ⟨h1,h2⟩
      have e1 := le_max_left x 0
      have e2 := le_max_left (-x) 0
      rw [h1] at e1
      rw [h2] at e2
      linarith
    · intro h; simp [h]
  hom := by
    intro x a ha
    change max (a*x) 0=a*max x 0
    by_cases hx : 0≤x
    · rw [max_eq_left hx,max_eq_left (mul_nonneg ha hx)]
    · rw [max_eq_right (le_of_not_ge hx),mul_zero,max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_ge hx))]
  triangle := by
    intro x y
    apply max_le
    · exact add_le_add (le_max_left _ _) (le_max_left _ _)
    · exact add_nonneg (le_max_right _ _) (le_max_right _ _)

theorem asymmetricWitness : model.p 1≠model.p (-1) := by norm_num [model]

#print axioms symZero
#print axioms symTriangle
#print axioms symNeg
#print axioms model
#print axioms asymmetricWitness
end LeanMathProofs.Range0351_0400.N0386
