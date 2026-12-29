import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
/-! Commutative whole-enveloping-algebra specialization of synaptic algebras.
Foulis–Pulmannová SA1–SA8, https://arxiv.org/pdf/1705.01011#page=6
In the commutative case commutant and bicommutant conditions (including SA8)
are automatic. The order-unit norm is specified by its closed-ball criterion,
together with its Archimedean ordered real-vector-space and order-unit laws.
-/
namespace LeanMathProofs.Range0601_0650.N0615
structure Syn (A : Type*) [CommRing A] [PartialOrder A] [Algebra ℝ A] where
  nrm : A → ℝ
  normNonneg : ∀ x, 0 ≤ nrm x
  addMono : ∀ a b c : A, a ≤ b → a+c ≤ b+c
  scalarMono : ∀ (r : ℝ), 0 ≤ r → ∀ a b : A, a ≤ b → r • a ≤ r • b
  unitPos : (0 : A) < 1
  arch : ∀ a b : A, (∀ n : ℕ, n • a ≤ b) → a ≤ 0
  orderUnit : ∀ a : A, ∃ n : ℕ, a ≤ n
  normBall : ∀ (a : A) (r : ℝ), 0 ≤ r →
    (nrm a ≤ r ↔ -(algebraMap ℝ A r) ≤ a ∧ a ≤ algebraMap ℝ A r)
  squarePos : ∀ a : A, 0 ≤ a*a
  sandwichPos : ∀ a b : A, 0 ≤ a → 0 ≤ b → 0 ≤ a*b*a
  annihilation : ∀ a b : A, 0 ≤ b → a*b*a = 0 → a*b = 0
  sqrtPos : ∀ a : A, 0 ≤ a → ∃ b : A, 0 ≤ b ∧ b*b = a
  carrier : ∀ a : A, ∃ p : A, p*p = p ∧ ∀ b : A, a*b = 0 ↔ p*b = 0
  invertible : ∀ a : A, 1 ≤ a → ∃ b : A, a*b = 1

theorem carrierUnique [CommRing A] {a p q : A}
    (hp : p*p = p) (hq : q*q = q)
    (ph : ∀ b, a*b = 0 ↔ p*b = 0) (qh : ∀ b, a*b = 0 ↔ q*b = 0) :
    p = q := by
  have hp' : p*(1-p) = 0 := by rw [mul_sub,mul_one,hp,sub_self]
  have hq' : q*(1-q) = 0 := by rw [mul_sub,mul_one,hq,sub_self]
  have h₁ := (qh (1-p)).mp ((ph (1-p)).mpr hp')
  have h₂ := (ph (1-q)).mp ((qh (1-q)).mpr hq')
  rw [mul_sub,mul_one, sub_eq_zero] at h₁ h₂
  exact h₂.trans ((mul_comm p q).trans h₁.symm)

noncomputable def model : Syn ℝ where
  nrm := abs
  normNonneg := abs_nonneg
  addMono := fun _ _ c h => add_le_add_right h c
  scalarMono := by
    intro r hr a b h
    exact mul_le_mul_of_nonneg_left h hr
  unitPos := zero_lt_one
  arch := by
    intro a b h
    by_contra hn
    have ha : 0 < a := lt_of_not_ge hn
    obtain ⟨n, hn⟩ := exists_nat_gt (b/a)
    have h₁ := h n
    rw [nsmul_eq_mul] at h₁
    have h₂ := (div_lt_iff₀ ha).mp hn
    exact (not_lt_of_ge h₁) h₂
  orderUnit := by
    intro a
    obtain ⟨n,hn⟩ := exists_nat_gt a
    exact ⟨n, hn.le⟩
  normBall := by
    intro a r _
    change |a| ≤ r ↔ -r ≤ a ∧ a ≤ r
    exact abs_le
  squarePos := fun a => mul_self_nonneg a
  sandwichPos := fun a b ha hb => mul_nonneg (mul_nonneg ha hb) ha
  annihilation := by
    intro a b _ h
    rcases mul_eq_zero.mp h with h'| h'
    · exact h'
    · simp [h']
  sqrtPos := fun a ha => ⟨Real.sqrt a, Real.sqrt_nonneg a, Real.mul_self_sqrt ha⟩
  carrier := by
    intro a
    by_cases ha : a = 0
    · exact ⟨0, by simp, by simp [ha]⟩
    · exact ⟨1, by simp, by intro b; simp [mul_eq_zero,ha]⟩
  invertible := by
    intro a ha
    refine ⟨a⁻¹, ?_⟩
    apply mul_inv_cancel₀
    linarith
#print axioms carrierUnique
#print axioms model
end LeanMathProofs.Range0601_0650.N0615
