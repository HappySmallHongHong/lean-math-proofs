import Mathlib.Tactic
/-! CMS COMC 2025 A2, official pp.2–3 (PDF p.3).
https://cms.math.ca/wp-content/uploads/2026/03/COMC2025-official-solutions-final.pdf#page=3 -/
namespace LeanMathProofs.Range0951_1000.N0992
open Finset
def decreasing (n : ℕ) : Prop :=
    if n<100 then n%10<n/10 else n%10<n/10%10 ∧ n/10%10<n/100
instance (n : ℕ) : Decidable (decreasing n) := by unfold decreasing; infer_instance
def twoDigit : Finset ℕ := (Icc 10 99).filter decreasing
def threeDigit : Finset ℕ := (Icc 100 500).filter decreasing
theorem membership (n : ℕ) :
    n∈twoDigit∪threeDigit ↔ 10≤n ∧ n≤500 ∧ decreasing n := by
  simp only [twoDigit,threeDigit,mem_union,mem_filter,mem_Icc]
  constructor
  · rintro (⟨h,hd⟩|⟨h,hd⟩) <;> exact ⟨by omega,by omega,hd⟩
  · rintro ⟨h1,h2,hd⟩
    by_cases h : n<100
    · exact Or.inl ⟨⟨h1,by omega⟩,hd⟩
    · exact Or.inr ⟨⟨by omega,h2⟩,hd⟩
set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
theorem counts : twoDigit.card=45 ∧ threeDigit.card=10 := by decide
theorem answer : (twoDigit∪threeDigit).card=55 := by
  rw [card_union_of_disjoint]
  · rw [counts.1,counts.2]
  · apply disjoint_left.mpr
    intro a ha hb
    simp only [twoDigit,threeDigit,mem_filter,mem_Icc] at ha hb
    omega
#print axioms membership
#print axioms answer
end LeanMathProofs.Range0951_1000.N0992
