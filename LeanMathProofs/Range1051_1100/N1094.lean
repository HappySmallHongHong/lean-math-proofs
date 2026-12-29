import Mathlib.Tactic
/-! Andy Liu, Selected Problems from Spring 2020, Mathematics Competitions
34(1) (2021), P2 p105, https://www.wfnmc.org/Journal%202021%201.pdf#page=107 .
Tournament of Towns 41 Junior A-level P2. Only integer legal transitions.
-/
namespace LeanMathProofs.Range1051_1100.N1094
inductive Reach : ℕ → Prop
  | zero : Reach 0
  | gold (h k : ℕ) : h=2*k ∧ 1≤k → Reach (k-1) → Reach h
  | silver (h k : ℕ) : h=3*k ∧ 1≤k → Reach (2*k-2) → Reach h
  | bronze (h k : ℕ) : h=4*k ∧ 1≤k → Reach (3*k-3) → Reach h

theorem every_even (h : ℕ) (he : 2∣h) : Reach h := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    by_cases h0 : h=0
    · subst h; exact Reach.zero
    · obtain ⟨k,hk⟩:=he
      by_cases hk0 : k%2=1
      · apply Reach.gold h k ⟨hk,by omega⟩
        exact ih (k-1) (by omega) ⟨(k-1)/2,by omega⟩
      · have hh : h=4*(k/2) := by omega
        let j:=k/2
        have hj : 1≤j := by dsimp [j]; omega
        apply Reach.bronze h j ⟨hh,hj⟩
        by_cases hj1 : j=1
        · rw [hj1]; exact Reach.zero
        · apply Reach.silver (3*j-3) (j-1) ⟨by omega,by omega⟩
          exact ih (2*(j-1)-2) (by omega) ⟨j-2,by omega⟩

theorem factorial_reaches : Reach (Nat.factorial 41) := by
  apply every_even
  exact Nat.dvd_factorial (by decide : 0<2) (by decide : 2≤41)
#print axioms every_even
#print axioms factorial_reaches
end LeanMathProofs.Range1051_1100.N1094
