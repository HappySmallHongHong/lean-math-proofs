import Mathlib
/-! Effantin DML15 (2025), Theorem3.1(a) p18. Actual square of P2 Cartesian C3 is complete K6 and exact proper five-edge coloring. -/
namespace LeanMathProofs.Range1901_1950.N1928
def adj (i j : Fin 6) : Bool := (i.val/3==j.val/3 && i != j) || (i.val%3==j.val%3 && i.val/3 != j.val/3)
def sq (i j : Fin 6) : Bool := i != j && (adj i j || decide (∃ k:Fin 6,adj i k=true ∧ adj k j=true))
def color (i j : Fin 6) : ℕ := if i=5 then j.val else if j=5 then i.val else 3*(i.val+j.val)%5
theorem square_complete : ∀ i j : Fin 6, sq i j=decide (i≠j) := by decide
theorem coloring : (∀ i j : Fin 6, color i j=color j i) ∧ (∀ i j : Fin 6, i≠j → color i j<5) ∧ (∀ i j k : Fin 6, i≠j → i≠k → j≠k → color i j≠color i k) := by decide
theorem lower (c : Fin 6 → Fin 6 → Fin 4) : ¬ (∀ i j k : Fin 6,i≠j → i≠k → j≠k → c i j≠c i k) := by
 intro h
 let f : Fin 5 → Fin 4 := fun j=>c 5 ⟨j.val,by omega⟩
 have hf : Function.Injective f := by
  intro a b he
  by_contra hn
  exact h 5 ⟨a.val,by omega⟩ ⟨b.val,by omega⟩ (by intro e; have hval:=congrArg (fun x:Fin 6=>x.val) e; simp at hval; omega) (by intro e; have hval:=congrArg (fun x:Fin 6=>x.val) e; simp at hval; omega) (by intro e;apply hn;exact Fin.ext (congrArg (fun x : Fin 6=>x.val) e)) he
 have z := Fintype.card_le_of_injective f hf
 simp at z
#print axioms LeanMathProofs.Range1901_1950.N1928.square_complete
#print axioms LeanMathProofs.Range1901_1950.N1928.coloring
#print axioms LeanMathProofs.Range1901_1950.N1928.lower
end LeanMathProofs.Range1901_1950.N1928
