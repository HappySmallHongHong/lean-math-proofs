import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! L.L. Thurstone, A Law of Comparative Judgment (1927), Case V,
https://brocku.ca/MeadProject/Thurstone/Thurstone_1927f.html.
Standardized comparative normal-score differences, measured in common
standard-deviation units. This is the latent-score equation, not Gaussian
distribution estimation. -/
noncomputable section
namespace LeanMathProofs.Range1051_1100.N1085
structure Comparisons (A : Type*) where
  z : A → A → ℝ
  scale : A → ℝ
  fit : ∀ a b, z a b=scale a-scale b
def Consistent {A : Type*} (z : A → A → ℝ) := ∀ a b c, z a b+z b c=z a c
theorem additive {A : Type*} (M : Comparisons A) : Consistent M.z := by
  intro a b c; rw [M.fit,M.fit,M.fit]; ring
theorem reconstruct {A : Type*} (z : A → A → ℝ) (a₀:A) (h:Consistent z) :
    ∃ scale:A→ℝ, ∀ a b, z a b=scale a-scale b := by
  refine ⟨fun a=>z a a₀,?_⟩
  intro a b
  linarith [h a b a₀]
theorem translationOnly {A : Type*} (M N : Comparisons A) (h:M.z=N.z) (base:A) :
    ∀ a, M.scale a-N.scale a=M.scale base-N.scale base := by
  intro a
  have h1:=M.fit a base
  have h2:=N.fit a base
  rw [h] at h1
  linarith
def model : Comparisons (Fin 3) where
  z a b := (a.val:ℝ)-b.val
  scale a := a.val
  fit _ _ := rfl
theorem modelExample : model.z 2 0=2 := by norm_num [model]
#print axioms additive
#print axioms reconstruct
#print axioms translationOnly
#print axioms model
#print axioms modelExample
end LeanMathProofs.Range1051_1100.N1085
