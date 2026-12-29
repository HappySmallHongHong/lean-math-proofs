import Mathlib.Tactic

namespace LeanMathProofs.Range1301_1350.N1348
/-! UKMT Cayley2024 Q2. Scoring: first 15 correct worth 5, next 5 and last 5 correct worth 6 each, wrong next −1 and wrong last −2. Total 80. Let a,b,d count correct in each group and c,e wrong in latter groups.
Official problem: https://ukmt.org.uk/wp-content/uploads/2024/03/Cayley-Mathematical-Olympiad-2024-Question-Paper-1-1.pdf#page=3 -/
def feasible (a b c d e : ℤ) : Prop :=
    0≤a ∧ a≤15 ∧ 0≤b ∧ 0≤c ∧ b+c≤5 ∧
    0≤d ∧ 0≤e ∧ d+e≤5 ∧ 5*a+6*b-c+6*d-2*e=80
theorem classify (n : ℤ) :
    (∃ a b c d e : ℤ, feasible a b c d e ∧ n=a+b+d) ↔
    n=14 ∨ n=15 ∨ n=16 ∨ n=17 := by
  constructor
  · rintro ⟨a,b,c,d,e,hs,rfl⟩
    unfold feasible at hs
    omega
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨4,5,0,5,0,by norm_num [feasible],by decide⟩
    · exact ⟨7,4,1,4,1,by norm_num [feasible],by decide⟩
    · exact ⟨10,3,2,3,2,by norm_num [feasible],by decide⟩
    · exact ⟨12,5,0,0,5,by norm_num [feasible],by decide⟩
#print axioms classify
end LeanMathProofs.Range1301_1350.N1348
