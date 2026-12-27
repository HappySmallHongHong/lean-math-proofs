import Mathlib.Tactic
import Mathlib.Data.Nat.Digits
namespace Batch23.AyadBouchennaReverseDivisibility
-- Ayad & Bouchenna, Integers 25 (2025), A37, Prop.1, p.2.
private theorem appendZ (b : ℤ) (xs ys : List ℕ) :
    Nat.ofDigits b (xs++ys)=Nat.ofDigits b xs+b^xs.length*Nat.ofDigits b ys := by
  induction xs with
  | nil => simp [Nat.ofDigits]
  | cons x xs ih =>
    simp only [List.cons_append, Nat.ofDigits, ih,List.length_cons,pow_succ]
    ring
private theorem altReverse (xs : List ℕ) :
    Nat.ofDigits (-1:ℤ) xs.reverse = (-1:ℤ)^(xs.length+1)*Nat.ofDigits (-1:ℤ) xs := by
  induction xs with
  | nil => simp [Nat.ofDigits]
  | cons x xs ih =>
    rw [List.reverse_cons,appendZ,ih,List.length_reverse]
    simp only [List.length_cons,Nat.ofDigits,pow_succ]
    ring
private theorem mod9or3 (k : ℕ) (hk : 10 ≡ 1 [MOD k]) (xs : List ℕ)
    (h : k ∣ Nat.ofDigits 10 xs) : k ∣ Nat.ofDigits 10 xs.reverse := by
  have h1 := Nat.ofDigits_modEq' 10 1 k hk xs
  have h2 := Nat.ofDigits_modEq' 10 1 k hk xs.reverse
  rw [Nat.ofDigits_one] at h1 h2
  rw [List.sum_reverse] at h2
  have hh := h2.trans h1.symm
  unfold Nat.ModEq at hh
  rw [Nat.dvd_iff_mod_eq_zero] at h ⊢
  omega
private theorem mod11 (xs : List ℕ) (h : 11 ∣ Nat.ofDigits 10 xs) :
    11 ∣ Nat.ofDigits 10 xs.reverse := by
  have h' : (11:ℤ) ∣ ((Nat.ofDigits 10 xs:ℕ):ℤ) := by exact_mod_cast h
  rw [Nat.coe_int_ofDigits] at h'
  have h1 := Nat.ofDigits_zmodeq' 10 (-1) 11 (by decide) xs
  have h2 := Nat.ofDigits_zmodeq' 10 (-1) 11 (by decide) xs.reverse
  have hz : (11:ℤ) ∣ Nat.ofDigits (-1:ℤ) xs := by
    have HD := Int.modEq_iff_dvd.mp h1
    convert dvd_add HD h' using 1; ring
  have hz' : (11:ℤ) ∣ Nat.ofDigits (-1:ℤ) xs.reverse := by
    rw [altReverse]
    exact dvd_mul_of_dvd_right hz _
  have h11 : (11:ℤ) ∣ Nat.ofDigits (10:ℤ) xs.reverse := by
    have HD := Int.modEq_iff_dvd.mp h2.symm
    convert dvd_add HD hz' using 1; ring
  have h11' : (11:ℤ) ∣ ((Nat.ofDigits 10 xs.reverse:ℕ):ℤ) := by
    simpa only [Nat.coe_int_ofDigits] using h11
  exact_mod_cast h11' 
theorem solution (d : ℕ) (hd : d ∣ 99) (xs : List ℕ)
    (h : d ∣ Nat.ofDigits 10 xs) : d ∣ Nat.ofDigits 10 xs.reverse := by
  have hb : d ≤ 99 := Nat.le_of_dvd (by decide) hd
  have hcases : d=1 ∨ d=3 ∨ d=9 ∨ d=11 ∨ d=33 ∨ d=99 := by
    interval_cases d <;> norm_num at *
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact one_dvd _
  · exact mod9or3 3 (by decide) xs h
  · exact mod9or3 9 (by decide) xs h
  · exact mod11 xs h
  · exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 3 11)
      (mod9or3 3 (by decide) xs (dvd_trans (by decide : 3∣33) h))
      (mod11 xs (dvd_trans (by decide : 11∣33) h))
  · exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 9 11)
      (mod9or3 9 (by decide) xs (dvd_trans (by decide : 9∣99) h))
      (mod11 xs (dvd_trans (by decide : 11∣99) h))
#print axioms solution
end Batch23.AyadBouchennaReverseDivisibility
