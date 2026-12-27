import Mathlib.Tactic
namespace Batch24.AffineFixedDivisorInvolution
-- INTEGERS 26 (2026) A143, Lemma 2, positive divisor complementary bijection.
theorem solution (n d a : ℤ) (hn : 0<n) (hd : 0<d) (hdiv : d∣n) :
    (n∣a*d-d ↔ n/d∣a-1) ∧ (n/d∣n) ∧ n/(n/d)=d := by
  obtain ⟨e,rfl⟩:=hdiv
  have he : 0<e := (mul_pos_iff_of_pos_left hd).mp hn
  have H : d*e/d=e := Int.mul_ediv_cancel_left _ (by omega)
  rw [H]
  refine ⟨?_,⟨d, by ring⟩,?_⟩
  · constructor
    · rintro ⟨q,hq⟩
      refine ⟨q,?_⟩
      have hh : d*(a-1-e*q)=0 := by nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hd.ne')
    · rintro ⟨q,hq⟩
      refine ⟨q,?_⟩
      nlinarith
  · rw [mul_comm]
    exact Int.mul_ediv_cancel_left _ he.ne'
#print axioms solution
end Batch24.AffineFixedDivisorInvolution
