import Mathlib.Tactic
import Mathlib.Data.Fintype.Card
/-! Andy Liu, Heaven and Earth, Mathematics Competitions 25(2) (2012), Earthly P24.
Assign exactly three distinct victims per sated fish. Each victim was eaten only
once; at least one fish survives. A reverse-order schedule realizes the witness. -/
namespace LeanMathProofs.Range0951_1000.N0952
theorem upper (k : ℕ) (eat : Fin k × Fin 3 → Fin 30)
    (inj : Function.Injective eat) (survivor : Fin 30)
    (hs : ∀ p, eat p ≠ survivor) : k≤9 := by
  have hn : ¬ Function.Surjective eat := fun h => by
    obtain ⟨p,hp⟩:=h survivor
    exact hs p hp
  have q:=Fintype.card_lt_of_injective_not_surjective eat inj hn
  simp at q
  omega
def eater (p : Fin 9 × Fin 3) : Fin 30 := ⟨3*p.1.val+p.2.val+1, by omega⟩
theorem witness_injective : Function.Injective eater := by
  intro p q h
  have hh:=congrArg Fin.val h
  change 3*p.1.val+p.2.val+1=3*q.1.val+q.2.val+1 at hh
  apply Prod.ext <;> apply Fin.ext <;> omega
theorem witness_survivor (p : Fin 9 × Fin 3) : eater p ≠ 0 := by
  intro h
  have hh:=congrArg Fin.val h
  change 3*p.1.val+p.2.val+1=0 at hh
  omega
theorem witness_order (p : Fin 9 × Fin 3) : p.1.val < (eater p).val := by
  change p.1.val<3*p.1.val+p.2.val+1
  omega
#print axioms upper
#print axioms witness_injective
#print axioms witness_survivor
#print axioms witness_order
end LeanMathProofs.Range0951_1000.N0952
