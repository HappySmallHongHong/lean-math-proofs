import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-! Cone normed spaces, positive-quadrant real value cone specialization,
https://journals.najah.edu/media/journals/full_texts/6_61w1g3w.pdf#page=3 .
The coordinatewise order, separation, absolute scalar homogeneity and
triangle give a scalar norm by taking the maximum coordinate.
-/
namespace LeanMathProofs.Range0401_0450.N0410
structure CN (V : Type) [AddCommGroup V] [Module ℝ V] where
  N : V→ℝ×ℝ
  pos : ∀ x, 0≤(N x).1 ∧ 0≤(N x).2
  sep : ∀ x, N x=(0,0) ↔ x=0
  hom : ∀ x (a:ℝ), N (a • x)=(|a| * (N x).1,|a| * (N x).2)
  tri : ∀ x y, (N (x+y)).1≤(N x).1+(N y).1 ∧
                  (N (x+y)).2≤(N x).2+(N y).2

variable {V : Type} [AddCommGroup V] [Module ℝ V] (C : CN V)
def scalar (x : V) := max (C.N x).1 (C.N x).2

theorem scalarSep (x : V) : scalar C x=0 ↔ x=0 := by
  constructor
  · intro h
    apply (C.sep x).mp
    unfold scalar at h
    have h1 := le_max_left (C.N x).1 (C.N x).2
    have h2 := le_max_right (C.N x).1 (C.N x).2
    rw [h] at h1 h2
    exact Prod.ext (le_antisymm h1 (C.pos x).1) (le_antisymm h2 (C.pos x).2)
  · intro hx
    simp [scalar,(C.sep x).mpr hx]

theorem scalarTriangle (x y : V) : scalar C (x+y)≤scalar C x+scalar C y := by
  unfold scalar
  apply max_le
  · exact (C.tri x y).1.trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (C.tri x y).2.trans (add_le_add (le_max_right _ _) (le_max_right _ _))

noncomputable def model : CN (ℝ×ℝ) where
  N := fun x => (|x.1|,|x.2|)
  pos := fun x => ⟨abs_nonneg _,abs_nonneg _⟩
  sep := by
    intro x
    constructor
    · intro h; apply Prod.ext
      · exact abs_eq_zero.mp (congrArg Prod.fst h)
      · exact abs_eq_zero.mp (congrArg Prod.snd h)
    · intro h; rw [h]; simp
  hom := by
    intro x a
    apply Prod.ext
    · change |a * x.1| = |a| * |x.1|
      rw [abs_mul]
    · change |a * x.2| = |a| * |x.2|
      rw [abs_mul]
  tri := fun x y => ⟨abs_add_le _ _,abs_add_le _ _⟩

#print axioms scalarSep
#print axioms scalarTriangle
#print axioms model
end LeanMathProofs.Range0401_0450.N0410
