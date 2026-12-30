import Mathlib

/- AmigoBCubedRefinement — Amigo et al 2009 §4.1 BCubed itemwise precision/recall printed p472
Two actual true classes (4 and10), predicted pure refinements and actual itemwise/tally pair scores with strict reverse rankings; generic algebraic refinement loss.
https://link.springer.com/content/pdf/10.1007/s10791-008-9066-8.pdf -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1851_1900.N1886
def avgB (m n a b : ℝ) := (a^2/m+(m-a)^2/m+b^2/n+(n-b)^2/n)/(m+n)
def choose2 (n : ℝ) := n*(n-1)/2
def pairRecall (m n a b : ℝ) := (choose2 a+choose2 (m-a)+choose2 b+choose2 (n-b))/(choose2 m+choose2 n)
theorem item_loss (m n a b : ℝ) (hm : 0 < m) (hn : 0 < n) :
 1-avgB m n a b=(2*a*(m-a)/m+2*b*(n-b)/n)/(m+n) := by
 have hd : m+n ≠ 0 := ne_of_gt (by positivity)
 unfold avgB; field_simp [ne_of_gt hm,ne_of_gt hn,hd]; ring
def truth (i : Fin 14) : Bool := decide (i.val < 4)
def predA (i : Fin 14) : Fin 3 := if i.val < 2 then 0 else if i.val < 4 then 1 else 2
def predB (i : Fin 14) : Fin 3 := if i.val < 4 then 0 else if i.val < 5 then 1 else 2
def equalTruth (i j : Fin 14) := truth i=truth j
def all : List (Fin 14) := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
def countT (i : Fin 14) : ℕ := (all.filter (fun j=>truth j==truth i)).length
def countBoth (p : Fin 14→Fin 3) (i : Fin 14) : ℕ :=
 (all.filter (fun j=>truth j==truth i && p j==p i)).length
def bcRecall (p : Fin 14→Fin 3) : ℚ := (all.map fun i=>(countBoth p i:ℚ)/countT i).sum/14
def pairs (p : Fin 14→Fin 3) : ℕ := (all.flatMap fun i=>all.filter (fun j=>decide (i < j) && truth i==truth j && p i==p j)).length
theorem tallyA : all.map (fun i=>(countBoth predA i,countT i))=
 [(2,4),(2,4),(2,4),(2,4),(10,10),(10,10),(10,10),(10,10),(10,10),(10,10),(10,10),(10,10),(10,10),(10,10)] := by decide
theorem tallyB : all.map (fun i=>(countBoth predB i,countT i))=
 [(4,4),(4,4),(4,4),(4,4),(1,10),(9,10),(9,10),(9,10),(9,10),(9,10),(9,10),(9,10),(9,10),(9,10)] := by decide
theorem actual_counts : bcRecall predA=6/7 ∧ bcRecall predB=61/70 ∧ pairs predA=47 ∧ pairs predB=42 := by
 have h (p : Fin 14→Fin 3) : bcRecall p=((all.map (fun i=>(countBoth p i,countT i))).map (fun ab : ℕ×ℕ =>(ab.1:ℚ)/ab.2)).sum/14 := by
   simp [bcRecall,List.map_map,Function.comp_def]
 refine ⟨?_,?_,?_,?_⟩
 · rw [h,tallyA]; norm_num
 · rw [h,tallyB]; norm_num
 · decide
 · decide
theorem ordering_reversal : avgB 4 10 2 10 < avgB 4 10 4 1 ∧ pairRecall 4 10 4 1 < pairRecall 4 10 2 10 := by
 norm_num [avgB,pairRecall,choose2]
theorem actual_pure_refinements : (∀ i j : Fin 14, predA i=predA j → truth i=truth j) ∧
 (∀ i j : Fin 14, predB i=predB j → truth i=truth j) := by decide
#print axioms actual_pure_refinements
#print axioms item_loss
#print axioms tallyA
#print axioms tallyB
#print axioms actual_counts
#print axioms ordering_reversal
end LeanMathProofs.Range1851_1900.N1886
