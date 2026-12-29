import Mathlib.Tactic
/-! CMS COMC 2025 A3, official p.4 (PDF p.5).
https://cms.math.ca/wp-content/uploads/2026/03/COMC2025-official-solutions-final.pdf#page=5
Least square integer >1 whose number of positive divisors is a square. -/
namespace LeanMathProofs.Range0951_1000.N0993
open Finset
def divisors (n : ℕ) : Finset ℕ := (Icc 1 n).filter (fun d=>d∣n)
def doublySquared (n : ℕ) : Prop :=
    1<n ∧ (∃ k : ℕ,n=k^2) ∧ (∃ m : ℕ,(divisors n).card=m^2)
theorem membership (n d : ℕ) (hn:0<n) :
    d∈divisors n ↔ 0<d ∧ d∣n := by
  simp only [divisors,mem_filter,mem_Icc]
  constructor
  · intro h; exact ⟨by omega,h.2⟩
  · intro h; exact ⟨⟨by omega,Nat.le_of_dvd hn h.2⟩,h.2⟩
theorem small_witness : doublySquared 36 := ⟨by decide,⟨6,by decide⟩,⟨3,by decide⟩⟩
theorem minimum (n : ℕ) (h : doublySquared n) : 36≤n := by
  rcases h with ⟨hn,⟨k,rfl⟩,m,hm⟩
  by_contra! hc
  have hk1 : 2≤k := by
    by_contra! hh
    interval_cases k <;> norm_num at hn
  have hk2 : k≤5 := by
    by_contra! hh
    have he : 6*6≤k*k := by gcongr <;> omega
    nlinarith
  interval_cases k
  · rw [show (divisors (2^2)).card=3 by decide] at hm
    have hm1 : m≤2 := by nlinarith
    interval_cases m <;> norm_num at hm
  · rw [show (divisors (3^2)).card=3 by decide] at hm
    have hm1 : m≤2 := by nlinarith
    interval_cases m <;> norm_num at hm
  · rw [show (divisors (4^2)).card=5 by decide] at hm
    have hm1 : m≤2 := by nlinarith
    interval_cases m <;> norm_num at hm
  · rw [show (divisors (5^2)).card=3 by decide] at hm
    have hm1 : m≤2 := by nlinarith
    interval_cases m <;> norm_num at hm
theorem answer : doublySquared 36 ∧ (∀ n, doublySquared n → 36≤n) :=
    ⟨small_witness,minimum⟩
#print axioms membership
#print axioms answer
end LeanMathProofs.Range0951_1000.N0993
