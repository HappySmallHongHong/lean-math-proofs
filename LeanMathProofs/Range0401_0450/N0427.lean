import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! De Luca and Termini, entropy of fuzzy sets, two-element universe
specialization. Sharpness means pointwise closer to a crisp endpoint on
the same half of the unit interval.
https://sipi.usc.edu/~kosko/Fuzzy_Entropy_conditioning.pdf#page=3 . -/
namespace LeanMathProofs.Range0401_0450.N0427
abbrev Fuzzy := {x : ℝ×ℝ // (0≤x.1 ∧ x.1≤1) ∧ (0≤x.2 ∧ x.2≤1)}
def sharp (a b : ℝ) := (a≤b ∧ b≤1/2) ∨ (1/2≤b ∧ b≤a)
def crisp (x : Fuzzy) := (x.val.1=0 ∨ x.val.1=1) ∧ (x.val.2=0 ∨ x.val.2=1)
noncomputable def complement (x : Fuzzy) : Fuzzy :=
 ⟨(1-x.val.1,1-x.val.2),⟨⟨by dsimp; linarith [x.property.1.2],by dsimp; linarith [x.property.1.1]⟩,
   ⟨by dsimp; linarith [x.property.2.2],by dsimp; linarith [x.property.2.1]⟩⟩⟩
structure Entropy where
  H : Fuzzy→ℝ
  range : ∀ x, 0≤H x ∧ H x≤1
  zero : ∀ x, H x=0 ↔ crisp x
  top : ∀ x, H x=1 ↔ x.val=(1/2,1/2)
  sym : ∀ x, H (complement x)=H x
  mono : ∀ x y, sharp x.val.1 y.val.1 → sharp x.val.2 y.val.2 → H x≤H y
noncomputable def halfway (x : Fuzzy) : Fuzzy :=
  ⟨((x.val.1+1/2)/2,(x.val.2+1/2)/2),⟨⟨by dsimp; linarith [x.property.1.1],by dsimp; linarith [x.property.1.2]⟩,
   ⟨by dsimp; linarith [x.property.2.1],by dsimp; linarith [x.property.2.2]⟩⟩⟩
theorem halfwayRaises (E : Entropy) (x : Fuzzy) : E.H x≤E.H (halfway x) := by
  apply E.mono
  · unfold sharp halfway; dsimp
    by_cases h : x.val.1≤1/2
    · exact Or.inl ⟨by linarith,by linarith⟩
    · exact Or.inr ⟨by linarith,by linarith⟩
  · unfold sharp halfway; dsimp
    by_cases h : x.val.2≤1/2
    · exact Or.inl ⟨by linarith,by linarith⟩
    · exact Or.inr ⟨by linarith,by linarith⟩
noncomputable def f (x : ℝ) := min x (1-x)
theorem fBounds (x : ℝ) (hx : 0≤x) (hy : x≤1) : 0≤f x ∧ f x≤1/2 := by
  unfold f
  constructor
  · exact le_min hx (by linarith)
  · by_cases h : x≤1-x
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right (le_of_not_ge h)]; linarith
theorem fZero (x : ℝ) : f x=0 ↔ x=0 ∨ x=1 := by
  unfold f
  by_cases h : x≤1-x
  · rw [min_eq_left h]; constructor
    · exact Or.inl
    · intro hh; rcases hh with hh|hh <;> linarith
  · rw [min_eq_right (le_of_not_ge h)]; constructor
    · intro hh; exact Or.inr (by linarith)
    · intro hh; rcases hh with hh|hh <;> linarith
theorem fTop (x : ℝ) : f x=1/2 ↔ x=1/2 := by
  unfold f; by_cases h : x≤1-x
  · rw [min_eq_left h]
  · rw [min_eq_right (le_of_not_ge h)]; constructor <;> intro hh <;> linarith
theorem fMono (x y : ℝ) (h : sharp x y) : f x≤f y := by
  unfold f
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [min_eq_left (by linarith : x≤1-x),min_eq_left (by linarith : y≤1-y)]
    exact h1
  · rw [min_eq_right (by linarith : 1-x≤x),min_eq_right (by linarith : 1-y≤y)]
    linarith
noncomputable def model : Entropy where
  H := fun x=>f x.val.1+f x.val.2
  range := by intro x; have h1:=fBounds _ x.property.1.1 x.property.1.2; have h2:=fBounds _ x.property.2.1 x.property.2.2; constructor <;> linarith
  zero := by
    intro x
    have h1:=fBounds _ x.property.1.1 x.property.1.2
    have h2:=fBounds _ x.property.2.1 x.property.2.2
    change f x.val.1+f x.val.2=0 ↔ crisp x
    unfold crisp
    rw [← fZero,← fZero]
    constructor
    · intro h; exact ⟨by linarith,by linarith⟩
    · rintro ⟨h,k⟩; linarith
  top := by
    intro x
    have h1:=fBounds _ x.property.1.1 x.property.1.2
    have h2:=fBounds _ x.property.2.1 x.property.2.2
    change f x.val.1+f x.val.2=1 ↔ x.val=(1/2,1/2)
    constructor
    · intro h
      exact Prod.ext ((fTop _).mp (by linarith)) ((fTop _).mp (by linarith))
    · intro h; rw [h]; have e: f (1/2)=1/2 := (fTop _).mpr rfl; change f (1/2)+f (1/2)=1; rw [e]; norm_num
  sym := by intro x; change f (1-x.val.1)+f (1-x.val.2)=_; unfold f; simp [min_comm]
  mono := by intro x y hx hy; exact add_le_add (fMono _ _ hx) (fMono _ _ hy)
#print axioms halfwayRaises
#print axioms model
end LeanMathProofs.Range0401_0450.N0427
