import Mathlib
namespace LeanMathProofs.Range1701_1750.N1732
/- Dossou-Olory JCMCC128 (2026), Lemma3.1 proof p124, exact attachment-count difference inequality; conditional on displayed combinatorial count formulas. -/
def changeLeft (l r a b : ℤ) := (r-1)*(l*a-b)
def changeRight (l r a b : ℤ) := (l-1)*(r*b-a)
theorem improve (l r a b : ℤ) (hl : 1<l) (hr : 1<r) (ha : 0<a) (hb : 0<b) :
    0<changeLeft l r a b ∨ 0<changeRight l r a b := by
  rcases le_total b a with h|h
  · left; unfold changeLeft
    apply mul_pos (by omega)
    nlinarith [mul_pos (by omega : 0<l-1) ha]
  · right; unfold changeRight
    apply mul_pos (by omega)
    nlinarith [mul_pos (by omega : 0<r-1) hb]
theorem change_witness : changeLeft 2 2 1 1 = 1 ∧ changeRight 2 2 1 1 = 1 := by
  norm_num [changeLeft,changeRight]
theorem count_improves (N Nleft Nright l r a b : ℤ) (hl : 1<l) (hr : 1<r)
    (ha : 0<a) (hb : 0<b) (hL : Nleft-N=changeLeft l r a b)
    (hR : Nright-N=changeRight l r a b) :
    N<Nleft ∨ N<Nright := by
  rcases improve l r a b hl hr ha hb with h|h <;> omega
def pathAdj (i j:ℕ) : Bool := i+1==j || j+1==i
def starAdj (i j:ℕ) : Bool := (i==1 && j != 1) || (j==1 && i != 1)
def grow (R:ℕ→ℕ→Bool) (mask:ℕ) (A:List ℕ) : List ℕ :=
  (List.range 4).filter (fun v=>mask.testBit v && (A.contains v || A.any (fun u=>R u v)))
def reach (R:ℕ→ℕ→Bool) (mask:ℕ) : ℕ→List ℕ
| 0 => ((List.range 4).filter (fun v=>mask.testBit v)).take 1
| k+1 => grow R mask (reach R mask k)
def connected (R:ℕ→ℕ→Bool) (mask:ℕ) : Bool :=
  mask != 0 && (List.range 4).all (fun v=>!mask.testBit v || (reach R mask 4).contains v)
def count (R:ℕ→ℕ→Bool) := ((List.range 16).filter (connected R)).length
theorem path_star_counts : count pathAdj=10 ∧ count starAdj=11 := by decide
#print axioms path_star_counts
#print axioms improve
#print axioms change_witness
#print axioms count_improves
end LeanMathProofs.Range1701_1750.N1732
