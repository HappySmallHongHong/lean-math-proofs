import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
/-! Marín, Rivas-Gervilla, Sánchez, Yager, specificity measures properties
2.1–2.3, https://digibug.ugr.es/bitstream/handle/10481/109204/specificityMeasuresandReferentialSuccess.pdf?isAllowed=y&sequence=1#page=3 .
Two-object universe, crisp singleton maximum, empty zero, antitonicity
among normal fuzzy sets. -/
namespace LeanMathProofs.Range0451_0500.N0483
abbrev F := {x : ℝ×ℝ // (0≤x.1∧x.1≤1)∧(0≤x.2∧x.2≤1)}
def empty : F := ⟨(0,0),⟨⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩⟩⟩
def singleton (a : F) := (a.val.1=1 ∧ a.val.2=0)∨(a.val.1=0 ∧ a.val.2=1)
def normal (a : F) := a.val.1=1∨a.val.2=1
structure Sp where
  S : F→ℝ
  range : ∀ a,0≤S a∧S a≤1
  maximum : ∀ a,S a=1↔singleton a
  zero : S empty=0
  mono : ∀ a b,normal a→normal b→a.val.1≤b.val.1→a.val.2≤b.val.2→S b≤S a
noncomputable def inflate (a : F) (t : ℝ) (h : 0≤t∧t≤1) : F :=
  ⟨(max a.val.1 t,max a.val.2 t),⟨⟨h.1.trans (le_max_right _ _),max_le a.property.1.2 h.2⟩,
     ⟨h.1.trans (le_max_right _ _),max_le a.property.2.2 h.2⟩⟩⟩
theorem inflationReduces (P : Sp) (a : F) (ha : normal a) (t : ℝ) (h : 0≤t∧t≤1) :
    P.S (inflate a t h)≤P.S a := by
  apply P.mono a _ ha
  · rcases ha with ha|ha
    · left; change max a.val.1 t=1; rw [ha,max_eq_left h.2]
    · right; change max a.val.2 t=1; rw [ha,max_eq_left h.2]
  · exact le_max_left _ _
  · exact le_max_left _ _
noncomputable def model : Sp where
  S := fun a=>|a.val.1-a.val.2|
  range := by
    intro a; refine ⟨abs_nonneg _,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith [a.property.1.1,a.property.1.2,a.property.2.1,a.property.2.2]
  maximum := by
    intro a; unfold singleton
    have h1:=a.property.1; have h2:=a.property.2
    by_cases h : a.val.1≤a.val.2
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      constructor
      · intro he; exact Or.inr ⟨by linarith,by linarith⟩
      · rintro (⟨h3,h4⟩|⟨h3,h4⟩) <;> linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
      constructor
      · intro he; exact Or.inl ⟨by linarith,by linarith⟩
      · rintro (⟨h3,h4⟩|⟨h3,h4⟩) <;> linarith
  zero := by simp [empty]
  mono := by
    intro a b ha hb h1 h2
    rcases ha with ha|ha
    · have hb1 : b.val.1=1 := by linarith [b.property.1.2]
      rw [ha,hb1,abs_of_nonneg (by linarith [b.property.2.2] : 0≤1-b.val.2),abs_of_nonneg (by linarith [a.property.2.2] : 0≤1-a.val.2)]
      linarith
    · have hb2 : b.val.2=1 := by linarith [b.property.2.2]
      rw [ha,hb2,abs_of_nonpos (by linarith [b.property.1.2] : b.val.1-1≤0),abs_of_nonpos (by linarith [a.property.1.2] : a.val.1-1≤0)]
      linarith
#print axioms inflationReduces
#print axioms model
end LeanMathProofs.Range0451_0500.N0483
