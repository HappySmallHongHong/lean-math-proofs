import Mathlib.Data.Rat.Defs
import Mathlib.Tactic
namespace LeanMathProofs.Range0751_0800.N0763
open Finset
def nums : Finset ℕ := (Icc 100 999).filter (fun n => n/100+n/10%10+n%10=24)
def digits : Finset (ℕ×ℕ×ℕ) :=
  ((Icc 6 9 : Finset ℕ) ×ˢ ((Icc 6 9 : Finset ℕ) ×ˢ (Icc 6 9 : Finset ℕ))).filter
      (fun p => p.1+p.2.1+p.2.2=24)
def encode (p : ℕ×ℕ×ℕ) := 100*p.1+10*p.2.1+p.2.2
lemma correspondence : nums=digits.image encode := by
  ext n
  simp only [nums,Finset.mem_filter,Finset.mem_Icc,Finset.mem_image]
  constructor
  · rintro ⟨⟨hn,hn'⟩,hs⟩
    refine ⟨(n/100,n/10%10,n%10),?_,?_⟩
    · simp only [digits,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
      change ((6≤n/100 ∧ n/100≤9) ∧ (6≤n/10%10 ∧ n/10%10≤9) ∧ 6≤n%10 ∧ n%10≤9) ∧ n/100+n/10%10+n%10=24
      omega
    · unfold encode
      change 100*(n/100)+10*(n/10%10)+n%10=n
      have hh : n/10/10=n/100 := by rw [Nat.div_div_eq_div_mul]
      omega
  · rintro ⟨⟨a,b,c⟩,hm,rfl⟩
    simp only [digits,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc] at hm
    change ((6≤a ∧ a≤9) ∧ (6≤b ∧ b≤9) ∧ 6≤c ∧ c≤9) ∧ a+b+c=24 at hm
    change (100≤100*a+10*b+c ∧ 100*a+10*b+c≤999) ∧
      (100*a+10*b+c)/100+(100*a+10*b+c)/10%10+(100*a+10*b+c)%10=24
    rcases hm with ⟨⟨⟨ha,ha'⟩,⟨hb,hb'⟩,hc,hc'⟩,hs⟩
    have hA : (100*a+10*b+c)/100=a := by omega
    have hDiv : (100*a+10*b+c)/10=10*a+b := by omega
    have hB : (100*a+10*b+c)/10%10=b := by rw [hDiv]; omega
    have hC : (100*a+10*b+c)%10=c := by omega
    rw [hA,hB,hC]
    omega
theorem count : nums.card=10 := by
  rw [correspondence,Finset.card_image_iff.mpr]
  · decide
  · intro x hx y hy h
    rcases x with ⟨a,b,c⟩
    rcases y with ⟨a',b',c'⟩
    change (a,b,c)∈digits at hx
    change (a',b',c')∈digits at hy
    simp only [digits,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc] at hx hy
    change ((6≤a ∧ a≤9) ∧ (6≤b ∧ b≤9) ∧ 6≤c ∧ c≤9) ∧ a+b+c=24 at hx
    change ((6≤a' ∧ a'≤9) ∧ (6≤b' ∧ b'≤9) ∧ 6≤c' ∧ c'≤9) ∧ a'+b'+c'=24 at hy
    change 100*a+10*b+c=100*a'+10*b'+c' at h
    have h1 : a=a' := by omega
    have h2 : b=b' := by omega
    have h3 : c=c' := by omega
    simp [h1,h2,h3]
theorem solution : (nums.card:ℚ)/(Finset.Icc 100 999 : Finset ℕ).card=1/90 := by
  rw [count,Nat.card_Icc]
  norm_num
#print axioms solution
end LeanMathProofs.Range0751_0800.N0763
