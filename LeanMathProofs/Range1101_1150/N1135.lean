import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! CEMC Hypatia 2004 Q4(c). Counts for green,yellow,red.
A move removes one from each of two distinct colours and adds two
to the third. The invariant survives even without donor restrictions. -/
namespace LeanMathProofs.Range1101_1150.N1135
open Finset
abbrev State := Fin 3 → ℤ
def start : State := ![3,4,5]
def step (s : State) (i : Fin 3) : State := fun j => if j=i then s j+2 else s j-1
def run (s : State) : List (Fin 3) → State
  | [] => s
  | i::ms => run (step s i) ms

theorem step_total (s : State) (i : Fin 3) :
    (∑ j, step s i j) = ∑ j, s j := by
  fin_cases i <;> simp [step,Fin.sum_univ_succ] <;> ring

theorem step_diff (s : State) (i : Fin 3) :
    (step s i 0-step s i 1)%3 = (s 0-s 1)%3 := by
  fin_cases i <;> simp [step] <;> omega

theorem run_total (s : State) (ms : List (Fin 3)) :
    (∑ j, run s ms j)=∑ j,s j := by
  induction ms generalizing s with
  | nil => rfl
  | cons i ms ih => rw [run,ih,step_total]

theorem run_diff (s : State) (ms : List (Fin 3)) :
    (run s ms 0-run s ms 1)%3=(s 0-s 1)%3 := by
  induction ms generalizing s with
  | nil => rfl
  | cons i ms ih => rw [run,ih,step_diff]

theorem monochromatic_impossible (ms : List (Fin 3)) :
    ¬ ((run start ms 1=0 ∧ run start ms 2=0) ∨
       (run start ms 0=0 ∧ run start ms 2=0) ∨
       (run start ms 0=0 ∧ run start ms 1=0)) := by
  have ht := run_total start ms
  rw [Fin.sum_univ_three,Fin.sum_univ_three] at ht
  have hs : start 0+start 1+start 2=12 := by decide
  rw [hs] at ht
  have hd := run_diff start ms
  have hstart : (start 0-start 1)%3=2 := by decide
  rw [hstart] at hd
  rintro (⟨h1,h2⟩|⟨h0,h2⟩|⟨h0,h1⟩) <;> omega

#print axioms monochromatic_impossible
end LeanMathProofs.Range1101_1150.N1135
