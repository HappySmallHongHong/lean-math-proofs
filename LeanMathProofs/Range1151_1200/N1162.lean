import Mathlib.Tactic

/-! Zabavsky, Domsha, Romaniv, Clear rings and clear elements,
Matematychni Studii 55 (2021), 3–9; clear element scaling lemma.
https://doi.org/10.30970/ms.55.1.3-9
An element is clear exactly when multiplication on both sides by a suitable
unit yields clean elements. The paper also proves all unit-regular elements
are clear. Here all unit witnesses are genuine Lean units. -/
namespace LeanMathProofs.Range1151_1200.N1162
variable {R : Type*} [Ring R]

def UnitRegular (a : R) : Prop := ∃ u : Rˣ, a*(u:R)*a=a
def Clean (a : R) : Prop := ∃ e : R, e*e=e ∧ ∃ u : Rˣ, a=e+(u:R)
def Clear (a : R) : Prop := ∃ r : R, UnitRegular r ∧ ∃ v : Rˣ, a=r+(v:R)

theorem clear_iff_unit_scaled_clean (a : R) :
    Clear a ↔ ∃ u : Rˣ, Clean ((u:R)*a) ∧ Clean (a*(u:R)) := by
  constructor
  · rintro ⟨r,⟨u,hu⟩,v,h⟩
    refine ⟨u,⟨(u:R)*r,?_,u*v,?_⟩,⟨r*(u:R),?_,v*u,?_⟩⟩
    · calc
        _ = (u:R)*(r*(u:R)*r) := by noncomm_ring
        _ = _ := by rw [hu]
    · rw [h,Units.val_mul,mul_add]
    · calc
        _ = (r*(u:R)*r)*(u:R) := by noncomm_ring
        _ = _ := by rw [hu]
    · rw [h,Units.val_mul,add_mul]
  · rintro ⟨u,⟨e,he,v,h⟩,_⟩
    refine ⟨(↑u⁻¹:R)*e,⟨u,?_⟩,u⁻¹*v,?_⟩
    · calc
        _ = (↑u⁻¹:R)*e*((u:R)*(↑u⁻¹:R))*e := by noncomm_ring
        _ = _ := by rw [Units.mul_inv, mul_one, mul_assoc,he]
    · calc
        a = (↑u⁻¹:R)*((u:R)*a) := by rw [← mul_assoc,Units.inv_mul,one_mul]
        _ = _ := by rw [h,mul_add,Units.val_mul]

theorem unit_regular_is_clear (a : R) (h : UnitRegular a) : Clear a := by
  obtain ⟨u,hu⟩ := h
  refine ⟨a-(↑u⁻¹:R),⟨-u,?_⟩,u⁻¹,?_⟩
  · change (a-(↑u⁻¹:R))*(-(u:R))*(a-(↑u⁻¹:R)) = _
    calc
      _ = -(a*(u:R)*a) + a*((u:R)*(↑u⁻¹:R)) + ((↑u⁻¹:R)*(u:R))*a -
        ((↑u⁻¹:R)*(u:R))*(↑u⁻¹:R) := by noncomm_ring
      _ = _ := by rw [hu,Units.mul_inv,Units.inv_mul]; noncomm_ring
  · simp

#print axioms clear_iff_unit_scaled_clean
#print axioms unit_regular_is_clear
end LeanMathProofs.Range1151_1200.N1162
