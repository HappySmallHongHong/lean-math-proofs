import Mathlib
namespace LeanMathProofs.Range1701_1750.N1746
/- Folster, JCMCC131 (2026), Corollary3.4 and 3.5 exact small fixed-column state enumeration. No game-over or height cap, as source. -/
abbrev Board := List (List Bool)
def drop (b:Board) (i:ℕ) (color:Bool) : Board :=
   b.set i ((b[i]?.getD []) ++ [color])
def next (bs:List Board) (n:ℕ) (color:Bool) :=
   (bs.flatMap (fun b => (List.range n).map (fun i=>drop b i color))).eraseDups
def reachable (n:ℕ) : ℕ→List Board
| 0 => [List.replicate n []]
| k+1 => next (reachable n k) n (k%2==0)
def allfull (b:Board) := b.all (fun c=>!c.isEmpty)
def t (n k:ℕ) := ((reachable n k).filter allfull).length
theorem count_4_3 : t 3 4=Nat.choose 3 2 * Nat.choose 4 2 := by decide
theorem count_4_4 : t 4 4=Nat.choose 3 3 * Nat.choose 4 2 := by decide
theorem count_3_2 : t 2 3=Nat.choose 2 1 * Nat.choose 3 2 := by decide
theorem balanced_unreachable : [[false,true],[false,true]] ∉ reachable 2 4 := by decide
#print axioms count_4_3
#print axioms count_4_4
#print axioms count_3_2
#print axioms balanced_unreachable
end LeanMathProofs.Range1701_1750.N1746
