import Mathlib.Tactic.Linarith
/-! CEMC Fryer 2013 Q4(c). A path of unit cardinal steps is represented by
the counts of its four directions; any such counts can be concatenated. -/
namespace LeanMathProofs.Range0901_0950.N0942
def reachable (k : ℕ) : Prop :=
  ∃ l r u d : ℕ, l+r+u+d=k ∧ l=r+7 ∧ u=d+12

theorem reachable_iff (k : ℕ) : reachable k ↔ ∃ t : ℕ, k=19+2*t := by
  constructor
  · rintro ⟨l,r,u,d,h,hl,hu⟩
    exact ⟨r+d, by omega⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t+7,t,12,0,by omega,rfl,by simp⟩

theorem answer : ((List.range 101).filter fun k => k≥19 && k%2==1).length=41 := by decide
theorem filter_exact (k : ℕ) :
    k ∈ ((List.range 101).filter fun k => k≥19 && k%2==1) ↔
      k≤100 ∧ reachable k := by
  rw [reachable_iff]
  simp [List.mem_filter]
  constructor
  · rintro ⟨h1,h2,h3⟩
    exact ⟨by omega, (k-19)/2, by omega⟩
  · rintro ⟨h,t,ht⟩
    omega
#print axioms reachable_iff
#print axioms answer
#print axioms filter_exact
end LeanMathProofs.Range0901_0950.N0942
