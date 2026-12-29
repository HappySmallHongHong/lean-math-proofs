import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic
open Finset
namespace LeanMathProofs.Range0401_0450.N0449
-- Every three consecutive positive integers inside 1..10 has first element 1..8.
def wickedSubsets := ((Finset.Icc 1 10 : Finset ℕ).powerset).filter
    (fun s => ∀ i : Fin 8, ¬ (i.val+1∈s ∧ i.val+2∈s ∧ i.val+3∈s))
theorem mem_iff (s : Finset ℕ) :
    s ∈ wickedSubsets ↔ s ⊆ Finset.Icc 1 10 ∧
      ∀ k : ℕ, ¬ (k ∈ s ∧ k+1 ∈ s ∧ k+2 ∈ s) := by
  simp only [wickedSubsets, mem_filter, mem_powerset]
  constructor
  · rintro ⟨hb,h⟩
    refine ⟨hb,?_⟩
    intro k hk
    have h1 := mem_Icc.mp (hb hk.1)
    have h2 := mem_Icc.mp (hb hk.2.2)
    have hi : k-1<8 := by omega
    have E1 : k-1+1=k := by omega
    have E2 : k-1+2=k+1 := by omega
    have E3 : k-1+3=k+2 := by omega
    exact h ⟨k-1,hi⟩ (by simpa only [E1,E2,E3] using hk)
  · rintro ⟨hb,h⟩
    refine ⟨hb,?_⟩
    intro i
    simpa only [Nat.add_assoc] using h (i.val+1)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
theorem solution : wickedSubsets.card=504 := by decide
#print axioms mem_iff
#print axioms solution
end LeanMathProofs.Range0401_0450.N0449
