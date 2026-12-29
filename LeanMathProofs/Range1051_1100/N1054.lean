import Mathlib.Tactic
/-! CMS COMC 2012 C4 parts (a),(b), official pp.28–29.
https://cms.math.ca/wp-content/uploads/2024/06/comc2012-official-solutions-en.pdf#page=28
Part (c) not claimed. -/
namespace LeanMathProofs.Range1051_1100.N1054
def super3 (x y z:ℕ) : Prop :=
    0<z ∧ z<y ∧ y<x ∧
    (∃ a:ℕ,x^2+y^2=a^2) ∧ (∃ b:ℕ,x^2+y^2+z^2=b^2)
def super4 (x y z w:ℕ) : Prop :=
    super3 x y z ∧ 0<w ∧ w<z ∧ (∃ c:ℕ,x^2+y^2+z^2+w^2=c^2)
theorem part_a (t:ℕ) : super3 32 t 9 ↔ t=24 := by
  constructor
  · rintro ⟨_,ht1,ht2,⟨a,ha⟩,⟨b,hb⟩⟩
    have haa : 32≤a := by
      by_contra! hh
      have hh' : a*a<32*32 := by gcongr
      nlinarith
    have hab : a<b := by
      by_contra! hh
      have hh' : b*b≤a*a := by gcongr
      nlinarith
    have hd : b-a≥1 := by omega
    have hp : (b-a)*(b+a)=81 := by
      have he : b^2=a^2+81 := by omega
      have hi : (b:ℤ)^2=(a:ℤ)^2+81 := by exact_mod_cast he
      have hp' : (((b-a:ℕ):ℤ)*((b+a:ℕ):ℤ))=81 := by
        rw [Nat.cast_sub hab.le,Nat.cast_add]
        nlinarith
      exact_mod_cast hp'
    have h1 : b-a=1 := by
      by_contra! hh
      have h2 : 2≤b-a := by omega
      have h3 : 65≤b+a := by omega
      have h4 : 2*65≤(b-a)*(b+a) := by gcongr
      omega
    have h2 : b+a=81 := by simpa [h1] using hp
    have h3 : a=40 := by omega
    have h4 : t^2=24^2 := by rw [h3] at ha; omega
    exact Nat.pow_left_injective (by decide : 2≠0) h4
  · rintro rfl
    exact ⟨by decide,by decide,by decide,⟨40,by decide⟩,⟨41,by decide⟩⟩
theorem part_b : ∃ x y z w:ℕ,x<200 ∧ super4 x y z w := by
  refine ⟨144,108,96,85,by decide,?_⟩
  exact ⟨⟨by decide,by decide,by decide,⟨180,by decide⟩,⟨204,by decide⟩⟩,
      by decide,by decide,⟨221,by decide⟩⟩
#print axioms part_a
#print axioms part_b
end LeanMathProofs.Range1051_1100.N1054
