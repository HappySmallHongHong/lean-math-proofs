import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.NormNum

namespace LeanMathProofs.Range0001_0050.N0041
-- Digits are taken from the permutations of the five distinct given digits.
def digits : List ℕ := [1,2,3,7,8]
def decimal (l : List ℕ) : ℕ := l.foldl (fun n d => 10*n+d) 0
def numbers : List ℕ := digits.permutations'.map decimal

set_option maxHeartbeats 3000000 in
set_option maxHeartbeats 3000000 in
theorem solutions :
    numbers.filter (fun n => numbers.contains (4*n)) = [17832,21783] ∨
    numbers.filter (fun n => numbers.contains (4*n)) = [21783,17832] := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem solution (a b : ℕ) : (a ∈ numbers ∧ b ∈ numbers ∧ b = 4*a) ↔
    (a=17832 ∧ b=71328) ∨ (a=21783 ∧ b=87132) := by
  constructor
  · rintro ⟨ha,hb,rfl⟩
    have ha' : a ∈ numbers.filter (fun n => numbers.contains (4*n)) := by
      simp [ha,hb]
    rcases solutions with h | h <;> rw [h] at ha' <;> simp at ha' <;> rcases ha' with rfl | rfl <;> decide +kernel
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> decide +kernel
end LeanMathProofs.Range0001_0050.N0041
#print axioms LeanMathProofs.Range0001_0050.N0041.solution
