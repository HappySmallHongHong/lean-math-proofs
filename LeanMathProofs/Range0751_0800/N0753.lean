import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Tactic
namespace LeanMathProofs.Range0751_0800.N0753
abbrev Move := Fin 9
abbrev Cell := Fin 16
def touches (m : Move) (c : Cell) : Bool :=
  decide (m.val/3 ≤ c.val/4 ∧ c.val/4 ≤ m.val/3+1 ∧
    m.val%3 ≤ c.val%4 ∧ c.val%4 ≤ m.val%3+1)
def oddMask (l : List Move) : Move → Bool := fun m => l.count m % 2 == 1
/-- Each cell is flipped once for every odd-multiplicity move that covers it. -/
def state (p : Move → Bool) (c : Cell) : Bool :=
  ((Finset.univ.filter (fun m : Move => p m && touches m c)).card % 2)==1
def checker (c : Cell) : Bool := ((c.val/4+c.val%4)%2)==1
def moves : List Move := [1,2,3,5,6,7]
def required : Move → Bool := oddMask moves
theorem unique_mask : ∀ p : Move→Bool, (∀ c, state p c=checker c) → ∀ m, p m=required m := by
  decide +kernel
theorem witness : (∀ c, state (oddMask moves) c=checker c) ∧ moves.length=6 := by decide +kernel
theorem minimum (l : List Move) (h : ∀ c, state (oddMask l) c=checker c) : 6≤l.length := by
  have he := unique_mask (oddMask l) h
  have hs : moves.toFinset ⊆ l.toFinset := by
    intro m hm
    have hm' : m∈moves := List.mem_toFinset.mp hm
    have hor : required m = true := by
      have H : ∀ m : Move, m∈moves → required m=true := by decide +kernel
      exact H m hm'
    have hh : oddMask l m=true := (he m).trans hor
    unfold oddMask at hh
    have hne : l.count m≠0 := by
      intro E; simp [E] at hh
    exact List.mem_toFinset.mpr (List.count_pos_iff.mp (by omega))
  have h1 := Finset.card_le_card hs
  have h2 := List.toFinset_card_le l
  have h3 : moves.toFinset.card=6 := by decide +kernel
  omega
#print axioms unique_mask
#print axioms witness
#print axioms minimum
end LeanMathProofs.Range0751_0800.N0753
