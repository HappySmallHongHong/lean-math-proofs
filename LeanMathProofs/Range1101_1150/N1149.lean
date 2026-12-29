import Mathlib.Tactic

/-! A classification of ring elements in skew PBW extensions,
Proposition 3.10, p.85 (2020).
https://dergipark.org.tr/tr/download/article-file/1198545#page=11
For reversible (Σ,Δ)-compatible rings, idempotents are fixed by every σ_i
and annihilated by every δ_i. Compatibility is the source zero-product
condition, and σ_i and δ_i are respectively ring endomorphisms and
σ_i-derivations. No extension construction is needed for this proposition. -/
namespace LeanMathProofs.Range1101_1150.N1149
variable {R : Type*} [Ring R] {I : Type*}

structure Compatible (σ : I → R →+* R) (δ : I → R →+ R) : Prop where
  sigma : ∀ i a b, a*b=0 ↔ a*σ i b=0
  delta : ∀ i a b, a*b=0 → a*δ i b=0
  derivation : ∀ i a b, δ i (a*b)=σ i a * δ i b + δ i a * b

theorem idempotent_fixed (σ : I → R →+* R) (δ : I → R →+ R)
    (h : Compatible σ δ) {e : R} (he : e*e=e) (i : I) :
    σ i e=e ∧ δ i e=0 := by
  have h1 : e*(1-e)=0 := by rw [mul_sub,mul_one,he,sub_self]
  have h2 : (1-e)*e=0 := by rw [sub_mul,one_mul,he,sub_self]
  have h3 := (h.sigma i e (1-e)).mp h1
  have h4 := (h.sigma i (1-e) e).mp h2
  rw [map_sub,map_one,mul_sub,mul_one] at h3
  rw [sub_mul,one_mul] at h4
  have hs : σ i e=e := (sub_eq_zero.mp h4).trans (sub_eq_zero.mp h3).symm
  have hd1 := h.delta i e (1-e) h1
  have hd2 := h.delta i (1-e) e h2
  have d1 : δ i 1=0 := by
    have H := h.derivation i 1 1
    simp only [mul_one,map_one,one_mul] at H
    have H' : δ i 1 + δ i 1 = δ i 1 + 0 := by rw [add_zero,← H]
    exact add_left_cancel H'
  rw [map_sub,d1,zero_sub,mul_neg,neg_eq_zero] at hd1
  rw [sub_mul,one_mul,hd1,sub_zero] at hd2
  exact ⟨hs,hd2⟩

#print axioms idempotent_fixed
end LeanMathProofs.Range1101_1150.N1149
