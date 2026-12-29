import Mathlib.Tactic
/- Symmetry 13(6), 919 (2021), Examples 1 and 2.
   Exact coefficient conditions in the field case (e.g. prime modulus).
   This companion does not assert the composite-modulus case. -/
namespace LeanMathProofs.Corrections.C0008
variable {K : Type*} [Field K]
def op (a x y : K) := a*x+(1-a)*y
def inv (a x y : K) := a⁻¹*x+(1-a⁻¹)*y
def r1 (b g x y : K) := b*x+g*y
def r2 (a b g x y : K) := a*g*x+(b+g-a*g)*y
def r3 (m x y : K) := m*x+(1-m)*y

/-- The five exact source singquandle conditions. -/
def SingOK (a b g : K) :=
  (∀ x y z, op a (r1 b g (inv a x y) z) y = r1 b g x (op a z y)) ∧
  (∀ x y z, r2 a b g (inv a x y) z = inv a (r2 a b g x (op a z y)) y) ∧
  (∀ x y z, op a (inv a y (r1 b g x z)) x = inv a (op a y (r2 a b g x z)) z) ∧
  (∀ x y, r2 a b g x y = r1 b g y (op a x y)) ∧
  (∀ x y, op a (r1 b g x y) (r2 a b g x y) = r2 a b g y (op a x y))

theorem sing_iff (a b g : K) (ha : a ≠ 0) :
    SingOK a b g ↔ (a-1)*(b+g-1)=0 := by
  constructor
  · intro h
    have hh := h.1 0 1 0
    have he : op a (r1 b g (inv a 0 1) 0) 1-r1 b g 0 (op a 0 1) = (a-1)*(b+g-1) := by
      unfold op inv r1
      field_simp [ha]
      ring
    rw [hh,sub_self] at he
    exact he.symm
  · intro h
    rcases mul_eq_zero.mp h with h|h
    · have he : a=1 := sub_eq_zero.mp h
      subst a
      unfold SingOK op inv r1 r2
      simp [add_comm]
    · have hg : g=1-b := by linear_combination h
      subst g
      refine ⟨?_,?_,?_,?_,?_⟩
      · intro x y z; unfold op inv r1; field_simp [ha]; ring
      · intro x y z; unfold op inv r2; field_simp [ha]; ring
      · intro x y z; unfold op inv r1 r2; field_simp [ha]; ring
      · intro x y; unfold op r1 r2; ring
      · intro x y; unfold op r1 r2; ring

/-- The four source additional oriented-bondle identities. -/
def BondOK (a m : K) :=
  (∀ x y z, r3 m y (inv a x z) = inv a (r3 m (op a y z) x) z) ∧
  (∀ x y z, r3 m x (op a y z) = op a (r3 m (inv a x z) y) z) ∧
  (∀ x y z, op a (inv a z (r3 m x y)) x = op a (inv a z y) (r3 m y x)) ∧
  (∀ x y, inv a (r3 m x y) y = r3 m (inv a x (r3 m y x)) y)

theorem bond_difference (a m x y : K) (ha : a ≠ 0) :
    inv a (r3 m x y) y-r3 m (inv a x (r3 m y x)) y =
      ((a-1)*m*(m-1))*(x-y)/a := by
  unfold inv r3
  field_simp [ha]
  ring

theorem bond_iff (a m : K) (ha : a ≠ 0) :
    BondOK a m ↔ (a-1)*m*(m-1)=0 := by
  constructor
  · intro h
    have hh := h.2.2.2 1 0
    have he := bond_difference a m 1 0 ha
    rw [hh,sub_self,sub_zero,mul_one] at he
    exact (div_eq_zero_iff.mp he.symm).resolve_right ha
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · intro x y z; unfold op inv r3; field_simp [ha]; ring
    · intro x y z; unfold op inv r3; field_simp [ha]; ring
    · intro x y z; unfold op inv r3; field_simp [ha]; ring
    · intro x y
      apply sub_eq_zero.mp
      rw [bond_difference a m x y ha,h,zero_mul,zero_div]

theorem sing_nontrivial (a b g : K) (ha : a ≠ 0) (h1 : a ≠ 1) :
    SingOK a b g ↔ b+g=1 := by
  rw [sing_iff a b g ha,mul_eq_zero,sub_eq_zero,sub_eq_zero]
  simp [h1]

theorem bond_nontrivial (a m : K) (ha : a ≠ 0) (h1 : a ≠ 1) :
    BondOK a m ↔ m*(m-1)=0 := by
  rw [bond_iff a m ha,mul_assoc,mul_eq_zero,sub_eq_zero]
  simp [h1]

#print axioms sing_iff
#print axioms bond_difference
#print axioms bond_iff
#print axioms sing_nontrivial
#print axioms bond_nontrivial
end LeanMathProofs.Corrections.C0008
