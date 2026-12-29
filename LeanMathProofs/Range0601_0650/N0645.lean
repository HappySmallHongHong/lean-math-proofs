import Mathlib.Data.Int.GCD
import Mathlib.Tactic

namespace LeanMathProofs.Range0601_0650.N0645

def seq (n : ℕ) : ℕ := n^2+2*n+50

theorem upper (n : ℕ) : Nat.gcd (seq n) (seq (n+1))≤197 := by
  let d := Nat.gcd (seq n) (seq (n+1))
  have h1 : d∣seq n := Nat.gcd_dvd_left _ _
  have h2 : d∣seq (n+1) := Nat.gcd_dvd_right _ _
  obtain ⟨k,hk⟩ := h1
  obtain ⟨l,hl⟩ := h2
  have hkz : ((seq n):ℤ)=(d:ℤ)*k := by exact_mod_cast hk
  have hlz : ((seq (n+1)):ℤ)=(d:ℤ)*l := by exact_mod_cast hl
  have he : (d:ℤ)*(4*(k:ℤ)-(2*(n:ℤ)+1)*((l:ℤ)-k))=197 := by
    simp only [seq,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at hkz hlz
    linear_combination -(2*(n:ℤ)+5)*hkz + (2*(n:ℤ)+1)*hlz
  have hd : (d:ℤ)∣(197:ℤ) := ⟨_,he.symm⟩
  have hdn : d∣197 := by exact_mod_cast hd
  exact Nat.le_of_dvd (by decide) hdn

theorem attained : Nat.gcd (seq 97) (seq 98)=197 := by decide +kernel

#print axioms upper
#print axioms attained
end LeanMathProofs.Range0601_0650.N0645
