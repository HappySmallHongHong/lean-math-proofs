import Mathlib.Tactic

namespace LeanMathProofs.Range0451_0500.N0468

theorem unique (s g c : ℕ) (hs : 0<s) (hg : 0<g) (hc : 0<c) :
    100*s+200*g+400*c=4700 ∧ 135*s+265*g+309*c=5155 ↔
    s=13 ∧ g=7 ∧ c=5 := by
  constructor
  · rintro ⟨h1,h2⟩
    omega
  · rintro ⟨rfl,rfl,rfl⟩
    decide

#print axioms unique
end LeanMathProofs.Range0451_0500.N0468
