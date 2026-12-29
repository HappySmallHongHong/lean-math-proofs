import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic
namespace LeanMathProofs.Range0801_0850.N0824
abbrev Cell := Fin 12 × Fin 12
abbrev Corner := Bool × Bool
def point (c : Corner) : Cell := (if c.1 then 11 else 0, if c.2 then 11 else 0)
def board (keep : Corner) : List Cell :=
  ((List.finRange 12).flatMap fun i => (List.finRange 12).map fun j => (i,j)).filter
    fun x => !(List.any [(false,false),(false,true),(true,false),(true,true)] fun c => c != keep && point c == x)
/-- A straight triomino has a starting cell along one axis in 0..9. -/
abbrev Tile := Bool × Fin 10 × Fin 12
def cellList (t : Tile) : List Cell :=
  (List.finRange 3).map fun d =>
    if t.1 then (⟨t.2.1.val+d.val,by omega⟩,t.2.2)
    else (t.2.2,⟨t.2.1.val+d.val,by omega⟩)
def colour (minus : Bool) (c : Cell) : Nat :=
  (c.1.val+(if minus then 12-c.2.val else c.2.val))%3

theorem each_tile (t : Tile) (m : Bool) (k : Fin 3) :
    (cellList t).countP (fun c => colour m c == k.val)=1 := by
  have h : ∀ (t : Tile) (m : Bool) (k : Fin 3),
    (cellList t).countP (fun c => colour m c == k.val)=1 := by decide +kernel
  exact h t m k

theorem tiles_count (ts : List Tile) (m : Bool) (k : Fin 3) :
    (ts.flatMap cellList).countP (fun c => colour m c == k.val)=ts.length := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [List.countP_append,each_tile,ih,Nat.add_comm]

theorem board_unbalanced (keep : Corner) :
    ∃ m : Bool, ∃ i j : Fin 3,
      (board keep).countP (fun c => colour m c == i.val) ≠
      (board keep).countP (fun c => colour m c == j.val) := by
  have h : ∀ keep : Corner, ∃ m : Bool, ∃ i j : Fin 3,
    (board keep).countP (fun c => colour m c == i.val) ≠
    (board keep).countP (fun c => colour m c == j.val) := by decide +kernel
  exact h keep

/-- A tiling with exactly one covering of every remaining square would be a permutation. -/
theorem impossible (keep : Corner) (ts : List Tile) :
    ¬ (ts.flatMap cellList).Perm (board keep) := by
  intro h
  obtain ⟨m,i,j,hne⟩ := board_unbalanced keep
  have hi := h.countP_eq (fun c => colour m c == i.val)
  have hj := h.countP_eq (fun c => colour m c == j.val)
  rw [tiles_count] at hi hj
  exact hne (hi.symm.trans hj)
#print axioms each_tile
#print axioms tiles_count
#print axioms board_unbalanced
#print axioms impossible
end LeanMathProofs.Range0801_0850.N0824
