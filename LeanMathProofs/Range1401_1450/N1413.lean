import Mathlib
namespace LeanMathProofs.Range1401_1450.N1413
def tri (n : ℕ) := n*(n+1)/2
def T2 (n : ℕ) : Prop := ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = tri a + tri b
theorem first_twenty_one (f : ℕ → ℂ)
    (h1 : f 1 = 1)
    (hm : ∀ m n : ℕ, Nat.Coprime m n → f (m*n) = f m*f n)
    (ha : ∀ a b : ℕ, T2 a → T2 b → f (a+b) = f a+f b)
    (h2 : f 2 ≠ 0) (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 21) : f n = n := by
  have t2 : T2 2 := ⟨1,1,by norm_num,by norm_num,by norm_num [tri]⟩
  have t4 : T2 4 := ⟨2,1,by norm_num,by norm_num,by norm_num [tri]⟩
  have t6 : T2 6 := ⟨2,2,by norm_num,by norm_num,by norm_num [tri]⟩
  have t7 : T2 7 := ⟨3,1,by norm_num,by norm_num,by norm_num [tri]⟩
  have t9 : T2 9 := ⟨3,2,by norm_num,by norm_num,by norm_num [tri]⟩
  have t12 : T2 12 := ⟨3,3,by norm_num,by norm_num,by norm_num [tri]⟩
  have t13 : T2 13 := ⟨4,2,by norm_num,by norm_num,by norm_num [tri]⟩
  have a0 := ha 2 2 t2 t2
  norm_num at a0
  have a1 := ha 2 4 t2 t4
  norm_num at a1
  have a2 := ha 2 12 t2 t12
  norm_num at a2
  have a3 := ha 7 7 t7 t7
  norm_num at a3
  have a4 := ha 6 4 t6 t4
  norm_num at a4
  have a5 := ha 4 4 t4 t4
  norm_num at a5
  have a6 := ha 2 7 t2 t7
  norm_num at a6
  have a7 := ha 4 7 t4 t7
  norm_num at a7
  have a8 := ha 4 9 t4 t9
  norm_num at a8
  have a9 := ha 7 9 t7 t9
  norm_num at a9
  have a10 := ha 4 13 t4 t13
  norm_num at a10
  have a11 := ha 7 12 t7 t12
  norm_num at a11
  have m0 := hm 2 3 (by decide)
  norm_num at m0
  have m1 := hm 2 7 (by decide)
  norm_num at m1
  have m2 := hm 3 4 (by decide)
  norm_num at m2
  have m3 := hm 2 5 (by decide)
  norm_num at m3
  have m4 := hm 2 9 (by decide)
  norm_num at m4
  have m5 := hm 4 5 (by decide)
  norm_num at m5
  have m6 := hm 3 5 (by decide)
  norm_num at m6
  have m7 := hm 3 7 (by decide)
  norm_num at m7

  have e3 : f 3 = 3 := by
    apply (mul_right_cancel₀ h2)
    linear_combination a1+a0-m0
  have e7 : f 7 = 7 := by
    apply (mul_right_cancel₀ h2)
    rw [e3] at m2
    linear_combination a2+3*a0-m1+m2
  have e2 : f 2 = 2 := by
    rw [e7] at m1 a3
    linear_combination (a3-m1)/7
  have e4 : f 4 = 4 := by linear_combination a0+2*e2
  have e6 : f 6 = 6 := by rw [e2,e3] at m0; norm_num at m0; exact m0
  have e5 : f 5 = 5 := by rw [e6,e4] at a4; rw [e2] at m3; linear_combination (a4-m3)/2
  have e8 : f 8 = 8 := by linear_combination a5+2*e4
  have e9 : f 9 = 9 := by linear_combination a6+e2+e7
  have e11 : f 11 = 11 := by linear_combination a7+e4+e7
  have e13 : f 13 = 13 := by linear_combination a8+e4+e9
  have e16 : f 16 = 16 := by linear_combination a9+e7+e9
  have e17 : f 17 = 17 := by linear_combination a10+e4+e13
  have e12 : f 12 = 12 := by rw [e3,e4] at m2; norm_num at m2; exact m2
  have e19 : f 19 = 19 := by linear_combination a11+e7+e12
  interval_cases n <;> norm_num [h1,e2,e3,e4,e5,e6,e7,e8,e9,e11,e12,e13,e16,e17,e19] at * <;> assumption
#print axioms first_twenty_one
end LeanMathProofs.Range1401_1450.N1413
