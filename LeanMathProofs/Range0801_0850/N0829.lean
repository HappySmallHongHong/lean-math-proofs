import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0801_0850.N0829
abbrev Cell := ℕ × ℕ
abbrev Tile := Bool × Cell
def cells (t : Tile) : List Cell :=
  let x := t.2.1
  let y := t.2.2
  if t.1 then [(x,y),(x+1,y),(x,y+1),(x+1,y+1)] else [(x,y)]
def board (n : ℕ) : List Cell :=
  (List.range n).flatMap fun i => (List.range n).map fun j => (i,j)
def bigCount (ts : List Tile) := ts.countP (fun t => t.1)
def smallCount (ts : List Tile) := ts.countP (fun t => !t.1)
def Tiling (n : ℕ) (ts : List Tile) : Prop :=
  0<n ∧ bigCount ts=smallCount ts ∧ (ts.flatMap cells).Perm (board n)

theorem area_tiles (ts : List Tile) :
    (ts.flatMap cells).length=4*bigCount ts+smallCount ts := by
  induction ts with
  | nil => simp [bigCount,smallCount]
  | cons t ts ih =>
    rcases t with ⟨b,x,y⟩
    cases b <;> simp [cells,bigCount,smallCount,List.countP_cons] at ih ⊢ <;> omega

theorem area_board (n : ℕ) : (board n).length=n*n := by
  simp [board,List.length_flatMap,List.map_map,Function.comp_def,List.sum_replicate]

def oddOdd (c : Cell) : Bool := c.1%2==1 && c.2%2==1

theorem large_odd (t : Tile) (ht : t.1=true) : (cells t).countP oddOdd=1 := by
  rcases t with ⟨b,x,y⟩
  simp at ht
  subst b
  simp [cells,oddOdd,List.countP_cons]
  have hx : x%2=0 ∨ x%2=1 := by omega
  have hy : y%2=0 ∨ y%2=1 := by omega
  rcases hx with h0|h1 <;> rcases hy with h2|h3 <;>
    simp_all [Nat.add_mod]

theorem odd_lower (ts : List Tile) :
    bigCount ts ≤ (ts.flatMap cells).countP oddOdd := by
  induction ts with
  | nil => simp [bigCount]
  | cons t ts ih =>
    unfold bigCount at ih
    change (t::ts).countP (fun t => t.1) ≤
      (cells t ++ ts.flatMap cells).countP oddOdd
    cases h : t.1
    · simp [List.countP_cons,h,List.countP_append]; exact Nat.le_trans ih (by omega)
    · rw [List.countP_append,large_odd t h]
      simp [List.countP_cons,h]
      omega

theorem minimum (n : ℕ) (ts : List Tile) (h : Tiling n ts) : 10≤n := by
  rcases h with ⟨hn,hc,hp⟩
  have he := hp.length_eq
  rw [area_tiles,area_board,←hc] at he
  by_contra! hn10
  have hn5 : n=5 := by
    interval_cases n <;> norm_num at he <;> omega
  subst n
  have hl := odd_lower ts
  have hh := hp.countP_eq oddOdd
  have hboard : (board 5).countP oddOdd=4 := by decide +kernel
  rw [hboard] at hh
  omega

def witness : List Tile :=
  ((List.range 4).flatMap fun i => (List.range 5).map fun j => (true,2*i,2*j)) ++
  ([8,9].flatMap fun i => (List.range 10).map fun j => (false,i,j))

theorem attainable : Tiling 10 witness := by
  refine ⟨by decide,by decide +kernel,by decide +kernel⟩
#print axioms area_tiles
#print axioms area_board
#print axioms large_odd
#print axioms odd_lower
#print axioms minimum
#print axioms attainable
end LeanMathProofs.Range0801_0850.N0829
