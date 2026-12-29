import Mathlib.Tactic
namespace LeanMathProofs.Range1251_1300.N1264
variable {R : Type*} [Ring R]
def Axis (R : Type*) [Ring R] : Prop :=
  ∀ a b : R, a*b=0 →
    (∀ r : R, ∃ s : R, a*r*b=b*s*a) ∧
    (∀ r : R, ∃ s : R, b*r*a=a*s*b)
def Semi (R : Type*) [Ring R] : Prop :=
  ∀ a b : R, a*b=0 → ∀ r : R, a*r*b=0
def Rev (R : Type*) [Ring R] : Prop :=
  ∀ a b : R, a*b=0 → b*a=0
/-- Saad–Zailaee, On Axis-Reversible Rings, Proposition 3. -/
theorem reversible_iff : Rev R ↔ Semi R ∧ Axis R := by
  constructor
  · intro hr
    have semi : Semi R := by
      intro a b hab r
      have t : b*(a*r)=0 := by rw [← mul_assoc,hr a b hab,zero_mul]
      exact hr b (a*r) t
    refine ⟨semi,?_⟩
    intro a b hab
    have hba := hr a b hab
    constructor
    · intro r
      exact ⟨0,by rw [semi a b hab r,semi b a hba 0]⟩
    · intro r
      exact ⟨0,by rw [semi b a hba r,semi a b hab 0]⟩
  · rintro ⟨hs,ha⟩ a b hab
    obtain ⟨s,hh⟩ := (ha a b hab).2 1
    simpa only [mul_one,hs a b hab s] using hh
#print axioms reversible_iff
end LeanMathProofs.Range1251_1300.N1264
