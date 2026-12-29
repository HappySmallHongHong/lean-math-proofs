import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
/-!
# CIMC 2023 B2(d)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2023/2023CIMC.html
For digits A,D in 1..9 and B,C in 0..9, the reverse-digit sum is
1001(A+D)+110(B+C), from decimal place values. Every pair of sums
s∈[2,18], t∈[0,18] is attainable by such digits, proven below.
To count distinct four-digit outputs keep exactly values in [1000,9999]
and take a finite image (duplicates are eliminated by Finset.image).
-/
namespace LeanMathProofs.Range0301_0350.N0340
def IsRD (m : ℕ) : Prop :=
  ∃ a b c d : ℕ, 1≤a ∧ a≤9 ∧ b≤9 ∧ c≤9 ∧ 1≤d ∧ d≤9 ∧
    m=(1000*a+100*b+10*c+d)+(1000*d+100*c+10*b+a)

theorem digit_sums_iff (m : ℕ) : IsRD m ↔
    ∃ s t : ℕ, 2≤s ∧ s≤18 ∧ t≤18 ∧ m=1001*s+110*t := by
  constructor
  · rintro ⟨a,b,c,d,ha,ha',hb,hc,hd,hd',hm⟩
    exact ⟨a+d,b+c,by omega,by omega,by omega,by omega⟩
  · rintro ⟨s,t,hs,hs',ht,hm⟩
    by_cases hs10 : s≤10 <;> by_cases ht9 : t≤9
    · exact ⟨1,t,0,s-1,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨1,9,t-9,s-1,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨9,t,0,s-9,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨9,9,t-9,s-9,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

def pairs : Finset (ℕ×ℕ) :=
  (((Finset.range 19) ×ˢ (Finset.range 19)).filter fun p =>
    2≤p.1 ∧ 1000≤1001*p.1+110*p.2 ∧ 1001*p.1+110*p.2<10000)
def outputs : Finset ℕ := pairs.image fun p => 1001*p.1+110*p.2

theorem output_spec (m : ℕ) :
    m∈outputs ↔ 1000≤m ∧ m<10000 ∧ IsRD m := by
  rw [outputs,Finset.mem_image,digit_sums_iff]
  constructor
  · rintro ⟨⟨s,t⟩,h,he⟩
    simp only [pairs,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at h
    rcases h with ⟨⟨hs,ht⟩,hs',hl,hu⟩
    exact ⟨by omega,by omega,s,t,hs',by omega,by omega,he.symm⟩
  · rintro ⟨hl,hu,s,t,hs,hs',ht,he⟩
    refine ⟨(s,t),?_,he.symm⟩
    simp only [pairs,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem count : outputs.card=143 := by decide
#print axioms digit_sums_iff
#print axioms output_spec
#print axioms count
end LeanMathProofs.Range0301_0350.N0340
