import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
/-! CEMC Hypatia2013 Q4(c). Integer frame thickness one, border k,
outer l by w, nonempty rectangular hole (l-2k) by (w-2k).
Surface area: two faces plus outer and inner vertical walls.
The expanded surface area is 4(k+1)(l+w-2k). -/
namespace LeanMathProofs.Range0951_1000.N0958
def valid (l w k : ℕ) : Prop := 0<k ∧ 2*k<w ∧ w≤l ∧
  4*(k+1)*(l+w-2*k)=532
theorem classify (l w k : ℕ) (h : valid l w k) :
    k=6 ∧ ((l=18 ∧ w=13) ∨ (l=17 ∧ w=14) ∨ (l=16 ∧ w=15)) := by
  rcases h with ⟨hk,hw,hwl,ha⟩
  have hbound : k≤10 := by
    by_contra! hh
    have h1 : 12≤k+1 := by omega
    have h2 : 24≤l+w-2*k := by omega
    have h3 := Nat.mul_le_mul h1 h2
    rw [mul_assoc] at ha
    omega
  interval_cases k <;> omega
theorem answer (l w : ℕ) : (∃ k, valid l w k) ↔
    (l=18 ∧ w=13) ∨ (l=17 ∧ w=14) ∨ (l=16 ∧ w=15) := by
  constructor
  · rintro ⟨k,h⟩
    exact (classify l w k h).2
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> exact ⟨6,by unfold valid; decide⟩
#print axioms classify
#print axioms answer
end LeanMathProofs.Range0951_1000.N0958
