import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
namespace LeanMathProofs.Range0701_0750.N0745
/-- With R fixed centrally, L uses one of five left positions; K,Y use two increasing right positions.
    The remaining seven slots receive E,E,E,T,T,N,N. The triple encodes the whole arrangement. -/
def ky : Finset (Fin 5 × Fin 5) := Finset.univ.filter (fun p => p.1<p.2)
def remaining : Finset (Finset (Fin 7) × Finset (Fin 7)) :=
  (((Finset.univ : Finset (Fin 7)).powersetCard 3) ×ˢ ((Finset.univ : Finset (Fin 7)).powersetCard 2)).filter (fun p => Disjoint p.1 p.2)
theorem ky_count : ky.card=10 := by decide +kernel
theorem remaining_count : remaining.card=210 := by decide +kernel
def encoded : Finset (Fin 5 × (Fin 5 × Fin 5) × (Finset (Fin 7) × Finset (Fin 7))) :=
  Finset.univ ×ˢ (ky ×ˢ remaining)
theorem answer : encoded.card=10500 := by
  rw [encoded,Finset.card_product,Finset.card_product,ky_count,remaining_count]
  decide +kernel
#print axioms ky_count
#print axioms remaining_count
#print axioms answer
end LeanMathProofs.Range0701_0750.N0745
