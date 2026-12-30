import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Digits
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! Official HMMT 2024-feb-gutsQ21.
    Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2024/feb/guts/problems.pdf#page=3
    Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2024/feb/guts/solutions.pdf#page=9
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1801_1850.N1834
open BigOperators

def table : List (List ℕ) := [[1, 1, 2, 3, 5, 8, 13, 21, 34], [1, 4, 9, 20, 40, 78, 147, 272, 495], [2, 9, 30, 80, 195, 441, 952, 1980, 4005], [3, 20, 80, 260, 735, 1904, 4620, 10680, 23760], [5, 40, 195, 735, 2380, 6930, 18690, 47520, 115335], [8, 78, 441, 1904, 6930, 22428, 66528, 184536, 485199], [13, 147, 952, 4620, 18690, 66528, 215292, 646932, 1831830]]
def value (x y:ℕ):ℕ := if x≤6 ∧ y≤8 then (table[x]!)[y]! else 0
def rhs (f:ℕ→ℕ→ℕ) (x y:ℕ):ℕ := (if 0<x then f (x-1) y else 0)+(if 0<y then f x (y-1) else 0)+(if 0<x ∧ 0<y then 2*f (x-1) (y-1) else 0)+(if 2≤x then f (x-2) y else 0)+(if 2≤y then f x (y-2) else 0)
theorem table_rec : ∀ x:Fin 7,∀ y:Fin 9, x.val+y.val>0→value x.val y.val=rhs value x.val y.val := by decide
theorem unique (f:ℕ→ℕ→ℕ) (h0:f 0 0=1) (hr:∀ x y,0<x+y→f x y=rhs f x y) : ∀ x y,x≤6→y≤8→f x y=value x y := by
  intro x y hx hy
  induction h:x+y using Nat.strong_induction_on generalizing x y with
  | h n ih =>
     by_cases hz:x+y=0
     · have h1:x=0:=by omega
       have h2:y=0:=by omega
       subst x; subst y; simpa [value,table] using h0
     rw [hr x y (by omega),table_rec ⟨x,by omega⟩ ⟨y,by omega⟩ (by change 0<x+y; omega)]
     unfold rhs
     have h1:0<x→f (x-1) y=value (x-1) y:=fun hpos=>ih (x-1+y) (by omega) _ _ (by omega) hy rfl
     have h2:0<y→f x (y-1)=value x (y-1):=fun hpos=>ih (x+(y-1)) (by omega) _ _ hx (by omega) rfl
     have h3:0<x ∧ 0<y→f (x-1) (y-1)=value (x-1) (y-1):=fun hp=>ih (x-1+(y-1)) (by omega) _ _ (by omega) (by omega) rfl
     have h4:2≤x→f (x-2) y=value (x-2) y:=fun hp=>ih (x-2+y) (by omega) _ _ (by omega) hy rfl
     have h5:2≤y→f x (y-2)=value x (y-2):=fun hp=>ih (x+(y-2)) (by omega) _ _ hx (by omega) rfl
     split_ifs <;> simp_all
theorem answer (f:ℕ→ℕ→ℕ) (h0:f 0 0=1) (hr:∀ x y,0<x+y→f x y=rhs f x y) : f 6 8=1831830 := by rw [unique f h0 hr 6 8 (by decide) (by decide)]; decide
#print axioms table_rec
#print axioms unique
#print axioms answer

end LeanMathProofs.Range1801_1850.N1834
