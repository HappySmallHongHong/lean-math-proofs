import Mathlib.Data.NNReal.Basic
import Mathlib.Tactic.NormNum
/-! Positive Shilkret integral characterized by aggregation, idempotence,
comonotonic maxitivity and homogeneity (two criteria), Greco & Rindone,
https://researchportal.port.ac.uk/ws/files/3525792/GRECO_2013_cright_FSS_Bipolar_fuzzy_integrals.pdf#page=4 .
Derive two-coordinate formula; the homogeneity is multiplicative,
unlike Sugeno's minimum law.
-/
namespace LeanMathProofs.Range0351_0400.N0375
def comono (x y : NNReal × NNReal) : Prop :=
 (x.1 ≤ x.2 ∧ y.1 ≤ y.2) ∨ (x.2 ≤ x.1 ∧ y.2 ≤ y.1)
structure Shilkret where
  I : NNReal × NNReal → NNReal
  idem : ∀ a, I (a,a)=a
  mono : ∀ x y, x.1 ≤ y.1 → x.2 ≤ y.2 → I x ≤ I y
  maxLaw : ∀ x y, comono x y → I (max x.1 y.1,max x.2 y.2) = max (I x) (I y)
  hom : ∀ c x, I (c*x.1,c*x.2) = c * I x

variable (F : Shilkret)
theorem orderedRepresentation (a b : NNReal) (h : a ≤ b) :
    F.I (a,b) = max a (b * F.I (0,1)) := by
  have hc : comono (a,a) (0,b) := Or.inl ⟨le_rfl,zero_le _⟩
  have hm := F.maxLaw (a,a) (0,b) hc
  simp only [max_eq_left (zero_le _),max_eq_right h,F.idem] at hm
  have hh := F.hom b (0,1)
  simp only [mul_zero,mul_one] at hh
  rw [hh] at hm
  exact hm

theorem bounds (a b : NNReal) : min a b ≤ F.I (a,b) ∧ F.I (a,b) ≤ max a b := by
  have h1 := F.mono (min a b,min a b) (a,b) (min_le_left _ _) (min_le_right _ _)
  have h2 := F.mono (a,b) (max a b,max a b) (le_max_left _ _) (le_max_right _ _)
  rw [F.idem] at h1 h2
  exact ⟨h1,h2⟩

def model : Shilkret where
  I := Prod.snd
  idem := by intros; rfl
  mono := by intro x y _ h; exact h
  maxLaw := by intros; rfl
  hom := by intros; rfl

#print axioms orderedRepresentation
#print axioms bounds
#print axioms model
end LeanMathProofs.Range0351_0400.N0375
