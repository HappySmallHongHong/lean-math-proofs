import Mathlib
namespace LeanMathProofs.Range1401_1450.N1423
/-- Ring A in the paper is Z/nZ; write affine semidirect product explicitly. -/
def mul {A : Type} [CommRing A] (g h : A × Aˣ) : A × Aˣ :=
  (g.1+(g.2:A)*h.1,g.2*h.2)
def inv {A : Type} [CommRing A] (g : A × Aˣ) : A × Aˣ :=
  (-((g.2⁻¹ : Aˣ):A)*g.1,g.2⁻¹)
def conjugate {A : Type} [CommRing A] (g h : A × Aˣ) : Prop :=
  ∃ k : A × Aˣ, mul (mul k g) (inv k) = h
theorem affine_conjugacy_orbit (n : ℕ) (_hn : 0<n)
    (a b : ZMod n) (u v : (ZMod n)ˣ) :
    conjugate (a,u) (b,v) ↔
    u=v ∧ ∃ y : (ZMod n)ˣ, ∃ x : ZMod n, b=(y:ZMod n)*a+(1-(u:ZMod n))*x := by
  have hformula (x : ZMod n) (y : (ZMod n)ˣ) :
      mul (mul (x,y) (a,u)) (inv (x,y)) =
        ((y:ZMod n)*a+(1-(u:ZMod n))*x,u) := by
    apply Prod.ext
    · simp only [mul, inv, Units.val_mul]
      have hy : (y:ZMod n)*((y⁻¹ : (ZMod n)ˣ):ZMod n)=1 := Units.mul_inv y
      calc
        x + (y:ZMod n)*a + ((y:ZMod n)*(u:ZMod n))*(-((y⁻¹ : (ZMod n)ˣ):ZMod n)*x)
            = x+(y:ZMod n)*a-((y:ZMod n)*((y⁻¹ : (ZMod n)ˣ):ZMod n))*(u:ZMod n)*x := by ring
        _ = _ := by rw [hy]; ring
    · simp only [mul,inv]
      rw [mul_comm y u,mul_assoc,mul_inv_cancel, mul_one]
  constructor
  · rintro ⟨⟨x,y⟩,h⟩
    rw [hformula] at h
    exact ⟨congrArg Prod.snd h, y,x,(congrArg Prod.fst h).symm⟩
  · rintro ⟨rfl,y,x,h⟩
    exact ⟨(x,y),by rw [hformula,h]⟩
#print axioms affine_conjugacy_orbit
end LeanMathProofs.Range1401_1450.N1423
