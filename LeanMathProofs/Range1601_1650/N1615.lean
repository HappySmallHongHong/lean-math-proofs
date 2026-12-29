import Mathlib
namespace LeanMathProofs.Range1601_1650.N1615
/- Atangana et al., EJGTA 2026 Proposition 1.1, switching of signed
circular colors, algebraic antipode/circle-distance interface. -/
variable {C V : Type*}
def shift (anti : C → C) (x : C) (b : Bool) : C := if b then anti x else x
def valid (anti : C → C) (far : C → C → Prop) (s : Bool) (x y : C) : Prop :=
  far (shift anti x s) y

theorem edge_switch (anti : C → C) (far : C → C → Prop)
    (ha : Function.Involutive anti)
    (hf : ∀ x y, far (anti x) (anti y) ↔ far x y)
    (s b c : Bool) (x y : C) :
    valid anti far (Bool.xor (Bool.xor s b) c) (shift anti x b) (shift anti y c) ↔
      valid anti far s x y := by
  have hcross : ∀ x y, far (anti x) y ↔ far x (anti y) := by
    intro u v
    simpa [ha v] using hf u (anti v)
  cases s <;> cases b <;> cases c <;>
    simp [valid, shift, ha, hf, hcross]

theorem switching_preserves_colorability (anti : C → C) (far : C → C → Prop)
    (ha : Function.Involutive anti)
    (hf : ∀ x y, far (anti x) (anti y) ↔ far x y)
    (E : V → V → Prop) (sign : V → V → Bool) (sw : V → Bool) :
    (∃ x : V → C, ∀ u v, E u v → valid anti far (sign u v) (x u) (x v)) ↔
    (∃ x : V → C, ∀ u v, E u v →
      valid anti far (Bool.xor (Bool.xor (sign u v) (sw u)) (sw v)) (x u) (x v)) := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨fun v => shift anti (x v) (sw v), ?_⟩
    intro u v huv
    exact (edge_switch anti far ha hf _ _ _ _ _).mpr (hx u v huv)
  · rintro ⟨x,hx⟩
    refine ⟨fun v => shift anti (x v) (sw v), ?_⟩
    intro u v huv
    have h := (edge_switch anti far ha hf (Bool.xor (Bool.xor (sign u v) (sw u)) (sw v))
      (sw u) (sw v) (x u) (x v)).mpr (hx u v huv)
    cases h1 : (sw u) <;> cases h2 : (sw v) <;> cases h3 : (sign u v) <;>
      simpa [h1,h2,h3] using h

#print axioms edge_switch
#print axioms switching_preserves_colorability
end LeanMathProofs.Range1601_1650.N1615
