import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0601_0650.N0635
instance : Fact (Nat.Prime 2) := ⟨by decide⟩
instance : Fact (Nat.Prime 5) := ⟨by decide⟩
lemma vzpow (p : ℕ) [Fact p.Prime] (a : ℚ) (ha : a≠0) (k : ℤ) :
    padicValRat p (a^k) = k*padicValRat p a := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,zpow_natCast,padicValRat.pow ha]
  | negSucc n =>
    rw [show Int.negSucc n=-(↑(n+1):ℤ) by omega, zpow_neg, zpow_natCast, padicValRat.inv, padicValRat.pow ha]
    ring
lemma v2 (a b : ℤ) : padicValRat 2 ((2:ℚ)^a*5^b)=a := by
  rw [padicValRat.mul (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (by norm_num)),
      vzpow 2 2 (by norm_num), vzpow 2 5 (by norm_num)]
  have h1 : padicValRat 2 (2:ℚ)=1 := by change padicValRat 2 ((2:ℕ):ℚ) = _; rw [← padicValRat_of_nat (p:=2) 2,padicValNat_self]; rfl
  have h2 : padicValRat 2 (5:ℚ)=0 := by change padicValRat 2 ((5:ℕ):ℚ) = _; rw [← padicValRat_of_nat (p:=2) 5,padicValNat.eq_zero_of_not_dvd (by decide)]; rfl
  rw [h1,h2]
  ring
lemma v5 (a b : ℤ) : padicValRat 5 ((2:ℚ)^a*5^b)=b := by
  rw [padicValRat.mul (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (by norm_num)),
      vzpow 5 2 (by norm_num), vzpow 5 5 (by norm_num)]
  have h1 : padicValRat 5 (2:ℚ)=0 := by change padicValRat 5 ((2:ℕ):ℚ) = _; rw [← padicValRat_of_nat (p:=5) 2,padicValNat.eq_zero_of_not_dvd (by decide)]; rfl
  have h2 : padicValRat 5 (5:ℚ)=1 := by change padicValRat 5 ((5:ℕ):ℚ) = _; rw [← padicValRat_of_nat (p:=5) 5,padicValNat_self]; rfl
  rw [h1,h2]
  ring
theorem part_c (m r : ℤ) :
    (2:ℚ)^(2*m+r)*5^(3*m-r)=2^ (7:ℤ)*5^(3:ℤ) ↔ m=2 ∧ r=3 := by
  constructor
  · intro h
    have h2 := congrArg (padicValRat 2) h
    have h5 := congrArg (padicValRat 5) h
    rw [v2,v2] at h2
    rw [v5,v5] at h5
    omega
  · rintro ⟨rfl,rfl⟩
    norm_num
theorem part_d (p q : ℤ) : (2:ℚ)^(p+q)*5^(p-q)≠80 := by
  intro h
  have h2 := congrArg (padicValRat 2) h
  have h5 := congrArg (padicValRat 5) h
  have hx : padicValRat 2 (80:ℚ)=4 := by rw [show (80:ℚ)=2^(4:ℤ)*5^(1:ℤ) by norm_num,v2]
  have hy : padicValRat 5 (80:ℚ)=1 := by rw [show (80:ℚ)=2^(4:ℤ)*5^(1:ℤ) by norm_num,v5]
  rw [v2,hx] at h2
  rw [v5,hy] at h5
  omega
#print axioms part_c
#print axioms part_d
end LeanMathProofs.Range0601_0650.N0635
