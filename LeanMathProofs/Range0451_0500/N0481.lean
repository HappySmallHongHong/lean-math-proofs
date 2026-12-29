import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
/-! Montes, Couso, Gil and Bertoluzza, divergence measure between fuzzy sets,
https://www.sciencedirect.com/science/article/pii/S0888613X02000634 .
Two-element universe specialization, contraction by intersection and
union of arbitrary common fuzzy set, unlike mere nested similarity. -/
namespace LeanMathProofs.Range0451_0500.N0481
abbrev F := {x : ℝ×ℝ // (0≤x.1 ∧ x.1≤1) ∧ (0≤x.2 ∧ x.2≤1)}
noncomputable def join (x y : F) : F :=
  ⟨(max x.val.1 y.val.1,max x.val.2 y.val.2),
  ⟨⟨x.property.1.1.trans (le_max_left _ _),max_le x.property.1.2 y.property.1.2⟩,
  ⟨x.property.2.1.trans (le_max_left _ _),max_le x.property.2.2 y.property.2.2⟩⟩⟩
noncomputable def meet (x y : F) : F :=
  ⟨(min x.val.1 y.val.1,min x.val.2 y.val.2),
  ⟨⟨le_min x.property.1.1 y.property.1.1,(min_le_left _ _).trans x.property.1.2⟩,
  ⟨le_min x.property.2.1 y.property.2.1,(min_le_left _ _).trans x.property.2.2⟩⟩⟩
structure Div where
  D : F→F→ℝ
  nonneg : ∀ x y,0≤D x y
  zero : ∀ x,D x x=0
  sym : ∀ x y,D x y=D y x
  joinShrink : ∀ x y z,D (join x z) (join y z)≤D x y
  meetShrink : ∀ x y z,D (meet x z) (meet y z)≤D x y
theorem clamp (D : Div) (x y a b : F) :
    D.D (meet (join x a) b) (meet (join y a) b)≤D.D x y :=
 (D.meetShrink (join x a) (join y a) b).trans (D.joinShrink x y a)
theorem absMax (x y z : ℝ) : |max x z-max y z|≤|x-y| := by
  by_cases hx : x≤z <;> by_cases hy : y≤z
  · simp [max_eq_right hx,max_eq_right hy]
  · rw [max_eq_right hx,max_eq_left (le_of_not_ge hy),abs_of_nonpos (by linarith : z-y≤0),abs_of_nonpos (by linarith : x-y≤0)]; linarith
  · rw [max_eq_left (le_of_not_ge hx),max_eq_right hy,abs_of_nonneg (by linarith : x-z≥0),abs_of_nonneg (by linarith : x-y≥0)]; linarith
  · rw [max_eq_left (le_of_not_ge hx),max_eq_left (le_of_not_ge hy)]
theorem absMin (x y z : ℝ) : |min x z-min y z|≤|x-y| := by
  by_cases hx : x≤z <;> by_cases hy : y≤z
  · rw [min_eq_left hx,min_eq_left hy]
  · rw [min_eq_left hx,min_eq_right (le_of_not_ge hy),abs_of_nonpos (by linarith : x-z≤0),abs_of_nonpos (by linarith : x-y≤0)]; linarith
  · rw [min_eq_right (le_of_not_ge hx),min_eq_left hy,abs_of_nonneg (by linarith : z-y≥0),abs_of_nonneg (by linarith : x-y≥0)]; linarith
  · simp [min_eq_right (le_of_not_ge hx),min_eq_right (le_of_not_ge hy)]
noncomputable def model : Div where
  D := fun x y=>|x.val.1-y.val.1|+|x.val.2-y.val.2|
  nonneg := fun _ _=>add_nonneg (abs_nonneg _) (abs_nonneg _)
  zero := by intro x; simp
  sym := by intro x y; rw [abs_sub_comm x.val.1 y.val.1,abs_sub_comm x.val.2 y.val.2]
  joinShrink := fun x y z=>add_le_add (absMax x.val.1 y.val.1 z.val.1) (absMax x.val.2 y.val.2 z.val.2)
  meetShrink := fun x y z=>add_le_add (absMin x.val.1 y.val.1 z.val.1) (absMin x.val.2 y.val.2 z.val.2)
#print axioms clamp
#print axioms model
end LeanMathProofs.Range0451_0500.N0481
