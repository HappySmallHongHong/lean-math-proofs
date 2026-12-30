import Mathlib
/-! DML15 (2025), Theorem3.1 p34. P4 path with cyclic permutation (0,2,1,3), proper balanced spanning forest edges 0/2 and corresponding closed Markov class. Actual path-edge intervals. -/
namespace LeanMathProofs.Range1901_1950.N1930
def sigma : Fin 4 → Fin 4 := ![2,3,1,0]
def arc (i j : Fin 3) : Prop := min (sigma ⟨i.val,by omega⟩).val (sigma ⟨i.val+1,by omega⟩).val ≤ j.val ∧ j.val < max (sigma ⟨i.val,by omega⟩).val (sigma ⟨i.val+1,by omega⟩).val
def inS (i : Fin 3) : Prop := i=0 ∨ i=2
instance (i j:Fin 3):Decidable (arc i j) := by unfold arc;infer_instance
instance (i:Fin 3):Decidable (inS i) := by unfold inS;infer_instance
theorem cycle : sigma 0=2 ∧ sigma 2=1 ∧ sigma 1=3 ∧ sigma 3=0 ∧ Function.Injective sigma := by decide
theorem forest_cover : (∀ v:Fin 4, v.val≤1 ∨ 2≤v.val) ∧ ({0,1}:Finset (Fin 4)).card=({2,3}:Finset (Fin 4)).card := by decide
theorem arc_exact : ∀ i j:Fin 3, arc i j ↔ (i=0∧j=2)∨(i=2∧j=0)∨(i=1∧(j=1∨j=2)) := by decide
theorem closed : ∀ i j:Fin 3, inS i → arc i j → inS j := by decide
theorem path_closed (j : Fin 3) (h : Relation.ReflTransGen arc 0 j) : inS j := by
 induction h with
 | refl => exact Or.inl rfl
 | tail _ hstep ih => exact closed _ _ ih hstep
theorem no_walk : ¬ Relation.ReflTransGen arc 0 1 := by
 intro h
 exact (by decide : ¬ inS 1) (path_closed 1 h)
#print axioms LeanMathProofs.Range1901_1950.N1930.cycle
#print axioms LeanMathProofs.Range1901_1950.N1930.forest_cover
#print axioms LeanMathProofs.Range1901_1950.N1930.arc_exact
#print axioms LeanMathProofs.Range1901_1950.N1930.closed
#print axioms LeanMathProofs.Range1901_1950.N1930.path_closed
#print axioms LeanMathProofs.Range1901_1950.N1930.no_walk
end LeanMathProofs.Range1901_1950.N1930
