import Mathlib.Data.Nat.Digits
import Mathlib.Tactic

namespace LeanMathProofs.Range0601_0650.N0643

theorem unique_digits (a b c : ℕ) (ha : 1≤a ∧ a≤9) (hb : b≤9) (hc : c≤9) :
    a+b+c+3*(100*a+10*b+c)=2020 ↔ a=6 ∧ b=6 ∧ c=7 := by
  constructor
  · intro h
    have hA : a=6 := by omega
    omega
  · rintro ⟨rfl,rfl,rfl⟩
    decide

theorem unique_number (n : ℕ) (hn : 100≤n ∧ n<1000) :
    (Nat.digits 10 n).sum+3*n=2020 ↔ n=667 := by
  have hencode : n=100*(n/100)+10*(n/10%10)+n%10 := by omega
  have hd : Nat.digits 10 n=[n%10,n/10%10,n/100] := by
    have h0 : n≠0 := by omega
    have h1 : n/10≠0 := by omega
    have h2 : n/100≠0 := by omega
    rw [Nat.digits_eq_cons_digits_div (by decide) h0,
      Nat.digits_eq_cons_digits_div (by decide) h1]
    have hh : n/10/10=n/100 := by omega
    rw [hh,Nat.digits_eq_cons_digits_div (by decide) h2]
    have hn3 : n/100/10=0 := by omega
    have hmod : n/100%10=n/100 := by omega
    rw [hn3,hmod,Nat.digits_zero]
  rw [hd]
  simp only [List.sum_cons,List.sum_nil,add_zero]
  constructor
  · intro h
    have H := (unique_digits (n/100) (n/10%10) (n%10) (by omega) (by omega) (by omega)).mp (by omega)
    omega
  · rintro rfl
    decide

#print axioms unique_digits
#print axioms unique_number
end LeanMathProofs.Range0601_0650.N0643
