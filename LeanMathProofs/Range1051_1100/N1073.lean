import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! CEMC Hypatia 2007 Q2(b), four pails.
Move i makes i the receiver, subtracting one from each other coordinate. -/
namespace LeanMathProofs.Range1051_1100.N1073
open Finset
abbrev State := Fin 4 → ℤ

def start : State := ![31,27,27,7]
def target : State := ![23,23,23,23]

def step (s : State) (i : Fin 4) : State := fun j =>
  if j=i then s j+3 else s j-1

def legal (s : State) (i : Fin 4) : Prop := ∀ j, j≠i → 0<s j

def run (s : State) : List (Fin 4) → State
  | [] => s
  | i::ms => run (step s i) ms

def legalRun (s : State) : List (Fin 4) → Prop
  | [] => True
  | i::ms => legal s i ∧ legalRun (step s i) ms

theorem total_step (s : State) (i : Fin 4) :
    (∑ j, step s i j) = ∑ j, s j := by
  fin_cases i <;> simp [Fin.sum_univ_four, step] <;> ring

theorem total_run (s : State) (ms : List (Fin 4)) :
    (∑ j, run s ms j) = ∑ j, s j := by
  induction ms generalizing s with
  | nil => rfl
  | cons i ms ih =>
      rw [run, ih, total_step]

theorem decrement_bound (s : State) (ms : List (Fin 4)) (j : Fin 4) :
    s j - (ms.length : ℤ) ≤ run s ms j := by
  induction ms generalizing s with
  | nil => simp [run]
  | cons i ms ih =>
    have hh := ih (step s i)
    have hstep : s j-1≤step s i j := by
      unfold step
      split <;> omega
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, run]
    omega

theorem minimum_moves (ms : List (Fin 4))
    (heq : ∀ i : Fin 4, run start ms i = run start ms 0) :
    8≤ms.length := by
  have ht := total_run start ms
  simp only [Fin.sum_univ_four,heq] at ht
  have hs : start 0 + start 1 + start 2 + start 3=92 := by decide
  rw [hs] at ht
  have h23 : run start ms 0=23 := by omega
  have hb := decrement_bound start ms 0
  have h31 : start 0=31 := by decide
  rw [h31,h23] at hb
  omega

def witness : List (Fin 4) := [3,3,3,3,3,3,1,2]

theorem witness_legal : legalRun start witness := by
  simp only [witness, legalRun, legal]
  decide

theorem witness_result : ∀ i : Fin 4, run start witness i = target i := by decide

theorem witness_length : witness.length=8 := by decide

#print axioms minimum_moves
#print axioms witness_legal
#print axioms witness_result
#print axioms witness_length
end LeanMathProofs.Range1051_1100.N1073
