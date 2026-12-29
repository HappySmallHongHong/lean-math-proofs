import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

namespace LeanMathProofs.Range0051_0100.N0100

def move (n m : ℕ) : Prop := m<n ∧ n-m≤n/2
def Losing (n : ℕ) : Prop := ∃ k : ℕ, n=2^k-1

-- The losing labels on a finite initial segment satisfy the exact game recurrence.
def Label (P : ℕ → Prop) : Prop :=
  ∀ n≤20, P n ↔ ∀ m, move n m → ¬P m

def smallLosing (n : ℕ) : Prop := n=0 ∨ n=1 ∨ n=3 ∨ n=7 ∨ n=15

theorem recurrence : Label smallLosing := by
  intro n hn
  constructor
  · intro h m hm hh
    unfold smallLosing at *
    unfold move at hm
    rcases h with rfl|rfl|rfl|rfl|rfl <;> omega
  · intro h
    unfold smallLosing
    by_contra hh
    have hc : (n=2) ∨ (4≤n ∧ n≤6) ∨ (8≤n ∧ n≤14) ∨ (16≤n ∧ n≤20) := by omega
    rcases hc with hn|hn|hn|hn
    · exact h 1 (by unfold move; omega) (by simp [smallLosing])
    · exact h 3 (by unfold move; omega) (by simp [smallLosing])
    · exact h 7 (by unfold move; omega) (by simp [smallLosing])
    · exact h 15 (by unfold move; omega) (by simp [smallLosing])

theorem unique_label (P : ℕ→Prop) (hP : Label P) (n : ℕ) (hn : n≤20) :
    P n ↔ smallLosing n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [hP n hn,recurrence n hn]
    constructor <;> intro h m hm
    · exact fun hsmall => h m hm ((ih m hm.1 (hm.1.le.trans hn)).mpr hsmall)
    · exact fun hlarge => h m hm ((ih m hm.1 (hm.1.le.trans hn)).mp hlarge)

theorem solution (P : ℕ→Prop) (hP : Label P) (take : ℕ) :
    (0<take ∧ take≤10 ∧ P (20-take)) ↔ take=5 := by
  rw [unique_label P hP (20-take) (by omega)]
  unfold smallLosing
  omega
end LeanMathProofs.Range0051_0100.N0100
#print axioms LeanMathProofs.Range0051_0100.N0100.recurrence
#print axioms LeanMathProofs.Range0051_0100.N0100.solution
