import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
namespace LeanMathProofs.Range0701_0750.N0702
abbrev D := Fin 10
abbrev Four := D × D × D × D
def valid (a b c d e f : D) : Prop :=
  a.val+b.val+c.val=d.val+e.val+f.val ∧ a.val+c.val+e.val=b.val+d.val+f.val
theorem reduction (a b c d e f : D) : valid a b c d e f ↔
    b=e ∧ a.val+c.val=d.val+f.val := by
  unfold valid
  constructor
  · intro h
    have he : b.val=e.val := by omega
    exact ⟨Fin.ext he,by omega⟩
  · rintro ⟨rfl,h⟩; omega
def four : Finset Four := Finset.univ.filter (fun p =>
  p.1.val+p.2.1.val=p.2.2.1.val+p.2.2.2.val)
theorem fourCount : four.card=670 := by decide +kernel
def encoded : Finset (D × Four) := Finset.univ.product four
theorem answer : encoded.card=6700 := by
  change (Finset.univ ×ˢ four).card=6700
  rw [Finset.card_product,fourCount]
  decide +kernel
#print axioms reduction
#print axioms fourCount
#print axioms answer
end LeanMathProofs.Range0701_0750.N0702
