import Mathlib
namespace LeanMathProofs.Range1601_1650.N1620
/- Munagi, JIS, Proposition 7, Eq.16 exponent-list encoding for ordered
factorizations of powers of 2; not the complete binomial enumeration. -/
def encode (l : List ℕ) : List ℕ := l.map (fun a => 2^a)

theorem factor_product (l : List ℕ) : (encode l).prod = 2^l.sum := by
  induction l with
  | nil => simp [encode]
  | cons a l ih =>
    change 2^a * (encode l).prod = 2^(a+l.sum)
    rw [ih, pow_add]

theorem copies_of_two (l : List ℕ) : (encode l).count 2 = l.count 1 := by
  induction l with
  | nil => simp [encode]
  | cons a l ih =>
    have ha : (2:ℕ)^a = 2 ↔ a=1 := by
      constructor
      · intro h
        have hh : (2:ℕ)^a = 2^1 := by simpa using h
        exact (Nat.pow_right_injective (by decide : 1 < 2)) hh
      · rintro rfl
        norm_num
    by_cases h : a = 1
    · subst a
      change (2^1 :: encode l).count 2 = (1 :: l).count 1
      simp [ih]
    · have hn : (2:ℕ)^a ≠ 2 := fun eq => h (ha.mp eq)
      change (2^a :: encode l).count 2 = (a :: l).count 1
      simp [ih, h, Ne.symm h, hn, Ne.symm hn]

#print axioms factor_product
#print axioms copies_of_two
end LeanMathProofs.Range1601_1650.N1620
