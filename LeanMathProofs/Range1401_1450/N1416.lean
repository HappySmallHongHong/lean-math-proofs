import Mathlib
namespace LeanMathProofs.Range1401_1450.N1416
theorem modular_remainder_extraction (a A B C : ℤ) (_hA : 0 < A) (hB : 0 < B)
    (hC : 2 ≤ C) (hdiv : C ∣ A) (hn : ¬ B ∣ A) (hmod : B % C = a % C)
    (_ha : a ≠ 0) :
    (a < 0 → |a| *(A/B%C) < C →
        (A%B)%C = |a| *(A/B%C)) ∧
    (0 < a → a+a*(A/B%C) < C →
        ((-A)%B)%C = a*(1+A/B%C)) := by
  have hAm : A ≡ 0 [ZMOD C] := Int.modEq_zero_iff_dvd.mpr hdiv
  have hBm : B ≡ a [ZMOD C] := hmod
  have hq : 0 ≤ A/B%C := Int.emod_nonneg _ (by omega)
  have hqm : A/B ≡ A/B%C [ZMOD C] := by simp [Int.ModEq]
  constructor
  · intro han hb
    have hx : A%B = A-B*(A/B) := Int.emod_def _ _
    have he := hAm.sub (hBm.mul hqm)
    have he' : A%B ≡ |a| *(A/B%C) [ZMOD C] := by
      simpa [← hx, abs_of_neg han, neg_mul] using he
    rw [he'.eq, Int.emod_eq_of_lt (by positivity) hb]
  · intro hap hb
    have hneg : (-A)/B = -(A/B)-1 := by
      rw [Int.neg_ediv,if_neg hn,Int.sign_eq_one_of_pos hB]
    have hx : (-A)%B = -A-B*((-A)/B) := Int.emod_def _ _
    rw [hneg] at hx
    have he : (-A)%B = B*(1+A/B)-A := by rw [hx]; ring
    have he' : (-A)%B ≡ a*(1+A/B%C) [ZMOD C] := by
      rw [he]
      simpa using (hBm.mul (hqm.add_left 1)).sub hAm
    rw [he'.eq, Int.emod_eq_of_lt (by positivity) (by linarith)]
#print axioms modular_remainder_extraction
end LeanMathProofs.Range1401_1450.N1416
