import Mathlib.Tactic
import Mathlib.Data.Finset.Card
/-! Andy Liu, Heaven and Earth, Mathematics Competitions 25(2) (2012), Heavenly P6.
Zero-based labels in Fin1000; original marked labels 1,16,31,... -/
namespace LeanMathProofs.Range0951_1000.N0956
def Marked (i : Fin 1000) : Prop := ∃ k : ℕ, (15*k)%1000=i.val
theorem marked_iff (i : Fin 1000) : Marked i ↔ i.val%5=0 := by
  constructor
  · rintro ⟨k,h⟩
    omega
  · intro h
    refine ⟨67*(i.val/5),?_⟩
    omega
def unmarked := (Finset.univ : Finset (Fin 1000)).filter (fun i => i.val%5≠0)
theorem count : unmarked.card=800 := by decide +kernel
theorem exact_membership (i : Fin 1000) : i∈unmarked ↔ ¬ Marked i := by
  simp [unmarked,marked_iff]
#print axioms marked_iff
#print axioms count
#print axioms exact_membership
end LeanMathProofs.Range0951_1000.N0956
