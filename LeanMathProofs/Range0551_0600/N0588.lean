import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.IntervalCases
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2020/2020FermatContest.html
Q11. Model occupied cells as finite subsets of the 5×5 grid (zero-based).
One move relocates one X to an empty cell. The minimum moves to a target
with the same number of occupied cells equals the number of missing
original X positions: each move removes at most one, and the removed and
inserted cell counts agree. Two initial rows contain four X's each. -/
namespace LeanMathProofs.Range0551_0600.N0588
abbrev Cell := Fin 5×Fin 5
def initial : Finset Cell :=
  {(0,0),(0,1),(0,2),(0,3),
   (1,0),(1,1),(1,2),(1,4),
   (2,0),(2,1),
   (3,0),(3,1),(3,3),
   (4,2),(4,3)}
def row (s : Finset Cell) (r : Fin 5) := s.filter (fun p => p.1=r)
def col (s : Finset Cell) (c : Fin 5) := s.filter (fun p => p.2=c)
def balanced (s : Finset Cell) : Prop :=
  (∀ r : Fin 5,(row s r).card=3) ∧ (∀ c : Fin 5,(col s c).card=3)
def move (s : Finset Cell) (a b : Cell) : Finset Cell := insert b (s.erase a)
def target := move (move initial (0,0) (2,4)) (1,1) (4,4)
theorem initial_rows : (row initial 0).card=4 ∧ (row initial 1).card=4 := by decide
theorem row_missing (s : Finset Cell) (r : Fin 5) (hi : (row initial r).card=4)
    (ht : (row s r).card=3) : ∃ p : Cell, p∈initial ∧ p.1=r ∧ p∉s := by
  classical
  by_contra h
  push_neg at h
  have hsub : row initial r ⊆ row s r := by
    intro p hp
    simp only [row,Finset.mem_filter] at hp ⊢
    exact ⟨h p hp.1 hp.2,hp.2⟩
  have H := Finset.card_le_card hsub
  omega
theorem lower (s : Finset Cell) (hb : balanced s) : 2≤(initial\s).card := by
  obtain ⟨p,hp,hrp,hpn⟩:=row_missing s 0 initial_rows.1 (hb.1 0)
  obtain ⟨q,hq,hrq,hqn⟩:=row_missing s 1 initial_rows.2 (hb.1 1)
  have hneq : p≠q := by
    intro he
    have hh := congrArg Prod.fst he
    rw [hrp,hrq] at hh
    exact (by decide : (0:Fin 5)≠1) hh
  have hsub : ({p,q}:Finset Cell) ⊆ initial\s := by
    intro x hx
    simp at hx
    rcases hx with rfl|rfl
    · exact Finset.mem_sdiff.mpr ⟨hp,hpn⟩
    · exact Finset.mem_sdiff.mpr ⟨hq,hqn⟩
  have hc := Finset.card_le_card hsub
  simpa [hneq] using hc
theorem attainable :
    (0,0)∈initial ∧ (2,4)∉initial ∧ (1,1)∈move initial (0,0) (2,4) ∧
    (4,4)∉move initial (0,0) (2,4) ∧ balanced target ∧ (initial\target).card=2 := by
  unfold balanced
  decide

/-- Even allowing arbitrary moves, each move can remove at most one
previously preserved original X. -/
theorem move_bound (s : Finset Cell) (a b : Cell) :
    (initial\move s a b).card ≤ (initial\s).card+1 := by
  have hsub : initial\move s a b ⊆ insert a (initial\s) := by
    intro x hx
    simp only [move,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase] at hx ⊢
    by_cases h : x=a
    · exact Or.inl h
    · exact Or.inr ⟨hx.1,fun hs => hx.2 (Or.inr ⟨h,hs⟩)⟩
  have hc := Finset.card_le_card hsub
  exact hc.trans (Finset.card_insert_le a (initial\s))
def play (s : Finset Cell) : List (Cell×Cell) → Finset Cell
  | [] => s
  | (a,b)::ms => play (move s a b) ms
theorem play_bound (s : Finset Cell) (ms : List (Cell×Cell)) :
    (initial\play s ms).card ≤ (initial\s).card+ms.length := by
  induction ms generalizing s with
  | nil => simp [play]
  | cons p ms ih =>
    rcases p with ⟨a,b⟩
    simp only [play,List.length_cons]
    have h1 := ih (move s a b)
    have h2 := move_bound s a b
    omega
theorem moves_lower (ms : List (Cell×Cell)) (hb : balanced (play initial ms)) :
    2≤ms.length := by
  have h1 := lower (play initial ms) hb
  have h2 := play_bound initial ms
  simp at h2
  omega

#print axioms move_bound
#print axioms play_bound
#print axioms moves_lower
#print axioms initial_rows
#print axioms row_missing
#print axioms lower
#print axioms attainable
end LeanMathProofs.Range0551_0600.N0588
