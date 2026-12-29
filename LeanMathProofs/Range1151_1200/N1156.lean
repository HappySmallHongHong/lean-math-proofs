import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic

/-! P. H. Tin, Rings in Which Every Quasi-nilpotent Element is Nilpotent,
Turk. J. Math. Comput. Sci. 17(1) (2025) 75–81, Proposition 2.24.
https://dergipark.org.tr/en/download/article-file/4772190#page=5
Every strongly weakly nil-clean ring is QN. Here quasi-nilpotence has the
source algebraic definition using invertibility against all commuting elements. -/
namespace LeanMathProofs.Range1151_1200.N1156
variable {R : Type*} [Ring R]

def QuasiNilpotent (a : R) : Prop := ∀ b : R, Commute a b → IsUnit (1-a*b)

def StrongWeakNilClean : Prop :=
  ∀ a : R, ∃ e n : R, IsIdempotentElem e ∧ IsNilpotent n ∧ Commute e n ∧
    (a=n+e ∨ a=n-e)

theorem nilpotent_qn {a : R} (ha : IsNilpotent a) : QuasiNilpotent a := by
  intro b hb
  obtain ⟨k,hk⟩ := ha
  apply IsNilpotent.isUnit_one_sub
  exact ⟨k, by rw [hb.mul_pow,hk,zero_mul]⟩

theorem qn_neg {a : R} (ha : QuasiNilpotent a) : QuasiNilpotent (-a) := by
  intro b hb
  have hc : Commute a (-b) := by
    unfold Commute SemiconjBy at hb ⊢
    simpa only [neg_mul,mul_neg] using hb
  simpa only [neg_mul,mul_neg] using ha (-b) hc

theorem positive_decomp {a e n : R} (ha : QuasiNilpotent a)
    (he : IsIdempotentElem e) (hn : IsNilpotent n) (hc : Commute e n)
    (hr : a=n+e) : IsNilpotent a := by
  have hu : IsUnit (1-a) := by simpa using ha 1 (Commute.one_right a)
  have hce : Commute e (1-a) := by
    unfold Commute SemiconjBy at hc ⊢
    rw [hr]
    calc
      _ = e - e*n - e*e := by noncomm_ring
      _ = e - n*e - e*e := by rw [hc]
      _ = _ := by noncomm_ring
  have hmul : e*(1-a) = -(e*n) := by
    rw [hr]
    change e*e=e at he
    calc
      _ = e-e*n-e*e := by noncomm_ring
      _ = _ := by rw [he]; noncomm_ring
  have hnil : IsNilpotent (e*n) := by
    obtain ⟨k,hk⟩ := hn
    exact ⟨k, by rw [hc.mul_pow,hk,mul_zero]⟩
  have hne : IsNilpotent e :=
    (hu.isNilpotent_mul_unit_of_commute_iff hce).mp (hmul ▸ hnil.neg)
  have he0 := he.eq_zero_of_isNilpotent hne
  simpa [hr,he0] using hn

theorem strongly_weakly_nil_clean_is_QN (h : StrongWeakNilClean (R := R)) :
    ∀ a : R, QuasiNilpotent a ↔ IsNilpotent a := by
  intro a
  refine ⟨?_,nilpotent_qn⟩
  intro ha
  obtain ⟨e,n,he,hn,hc,hr | hr⟩ := h a
  · exact positive_decomp ha he hn hc hr
  · have hn' : IsNilpotent (-a) := positive_decomp (qn_neg ha) he hn.neg hc.neg_right (by rw [hr]; noncomm_ring)
    exact isNilpotent_neg_iff.mp hn'

#print axioms nilpotent_qn
#print axioms qn_neg
#print axioms positive_decomp
#print axioms strongly_weakly_nil_clean_is_QN
end LeanMathProofs.Range1151_1200.N1156
