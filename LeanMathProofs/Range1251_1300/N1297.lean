import Mathlib.Tactic

namespace LeanMathProofs.Range1251_1300.N1297
/-! UKMT Cayley2023 question 6. Three colours, initial counts (7,8,9). Legal same-colour drawing leaves counts unchanged; different colours lose 1 each and gain 1 of third.
Primary source: https://ukmt.org.uk/wp-content/uploads/2023/08/Cayley_2023_Paper.pdf#page=3 -/
inductive Step : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → Prop
-- Identity transitions never enlarge the reachable set, even when a draw is unavailable.
| same (r b y : ℕ) : Step (r,b,y) (r,b,y)
| rb (r b y : ℕ) : Step (r+1,b+1,y) (r,b,y+1)
| ry (r b y : ℕ) : Step (r+1,b,y+1) (r,b+1,y)
| bys (r b y : ℕ) : Step (r,b+1,y+1) (r+1,b,y)
inductive Reach : ℕ × ℕ × ℕ → Prop
| init : Reach (7,8,9)
| more {p q} : Reach p → Step p q → Reach q
abbrev Invariant (p : ℕ × ℕ × ℕ) : Prop :=
  (p.1%2=1 ∧ p.2.1%2=0 ∧ p.2.2%2=1) ∨
  (p.1%2=0 ∧ p.2.1%2=1 ∧ p.2.2%2=0)
theorem invariant {p} (h : Reach p) : Invariant p := by
  induction h with
  | init => decide
  | more h s ih => cases s <;> simp only [Invariant] at * <;> omega
theorem terminal {r b y : ℕ} (h : Reach (r,b,y)) (hmono : (r=0 ∧ b=0) ∨ (b=0 ∧ y=0) ∨ (r=0 ∧ y=0)) :
    r=0 ∧ y=0 ∧ 0<b := by
  have hi := invariant h
  simp only [Invariant] at hi
  omega
theorem terminalReachable : Reach (0,13,0) := by
  have h : Reach (7,8,9) := Reach.init
  have h1 : Reach (6,7,10) := Reach.more h (Step.rb 6 7 9)
  have h2 : Reach (5,8,9) := Reach.more h1 (Step.ry 5 7 9)
  have h3 : Reach (4,9,8) := Reach.more h2 (Step.ry 4 8 8)
  have h4 : Reach (3,10,7) := Reach.more h3 (Step.ry 3 9 7)
  have h5 : Reach (2,11,6) := Reach.more h4 (Step.ry 2 10 6)
  have h6 : Reach (1,12,5) := Reach.more h5 (Step.ry 1 11 5)
  have h7 : Reach (0,13,4) := Reach.more h6 (Step.ry 0 12 4)
  -- A yellow-blue mix creates red; then red-yellow mix converts two yellow to no yellow.
  have h8 : Reach (1,12,3) := Reach.more h7 (Step.bys 0 12 3)
  have h9 : Reach (0,13,2) := Reach.more h8 (Step.ry 0 12 2)
  have h10 : Reach (1,12,1) := Reach.more h9 (Step.bys 0 12 1)
  have h11 : Reach (0,13,0) := Reach.more h10 (Step.ry 0 12 0)
  exact h11
#print axioms invariant
#print axioms terminal
#print axioms terminalReachable
end LeanMathProofs.Range1251_1300.N1297
