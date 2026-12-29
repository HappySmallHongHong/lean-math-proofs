import Mathlib.Tactic
/-! CMS COMC 2024 B3, official PDF p.6.
https://cms.math.ca/wp-content/uploads/2025/01/COMC2024-official-solutions.pdf#page=6
Find fifth smallest sum of four distinct integers specified by min/max constraints. -/
namespace LeanMathProofs.Range0951_1000.N0990
def feasible (a b c d : ℤ) : Prop :=
    a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧
    min a b=2 ∧ min b c=0 ∧ max a c=2 ∧ max c d=4
theorem classification (a b c d : ℤ) :
    feasible a b c d ↔ a=2 ∧ c=0 ∧ d=4 ∧ (b=3 ∨ 5≤b) := by
  unfold feasible
  simp only [min_def,max_def]
  split_ifs <;> omega
def possible (s : ℤ) : Prop := ∃ a b c d : ℤ, feasible a b c d ∧ a+b+c+d=s
theorem sums (s : ℤ) : possible s ↔ s=9 ∨ 11≤s := by
  constructor
  · rintro ⟨a,b,c,d,h,hs⟩
    rw [classification] at h
    omega
  · intro hs
    refine ⟨2,s-6,0,4,(classification ..).mpr ?_,by omega⟩
    omega
theorem first_five :
    possible 14 ∧ ∀ s, s≤14 → (possible s ↔ s=9 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14) := by
  constructor
  · exact (sums _).mpr (by omega)
  · intro s hs; rw [sums]; omega
#print axioms classification
#print axioms first_five
end LeanMathProofs.Range0951_1000.N0990
