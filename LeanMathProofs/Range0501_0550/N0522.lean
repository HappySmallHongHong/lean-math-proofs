import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace LeanMathProofs.Range0501_0550.N0522

abbrev Word := Fin 5 → Fin 3

def good (w : Word) : Bool :=
  (List.range 4).all (fun i => decide ((w ⟨i%5,Nat.mod_lt _ (by decide)⟩).val ≤
      (w ⟨(i+1)%5,Nat.mod_lt _ (by decide)⟩).val+1) && decide (
    (w ⟨(i+1)%5,Nat.mod_lt _ (by decide)⟩).val ≤
      (w ⟨i%5,Nat.mod_lt _ (by decide)⟩).val+1))

def encode (w : Word) : ℕ :=
  10000*((w 0).val+1)+1000*((w 1).val+1)+100*((w 2).val+1)+
    10*((w 3).val+1)+(w 4).val+1

def nums : Finset ℕ := ((Finset.univ : Finset Word).filter (fun w => good w=true)).image encode

theorem membership (n : ℕ) : n∈nums ↔
    ∃ w : Word, good w=true ∧ encode w=n := by simp [nums]

theorem count : nums.card=99 := by decide +kernel

#print axioms membership
#print axioms count
end LeanMathProofs.Range0501_0550.N0522
