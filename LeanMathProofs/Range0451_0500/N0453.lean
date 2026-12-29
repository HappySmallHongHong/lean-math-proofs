import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2021/2021CIMC.html
A6. Twelve distinct physical socks, paired (2i,2i+1) for i=0..5.
All unordered four-element samples are equiprobable since every sample
has exactly 4! ordered draws. Count those containing exactly one whole pair. -/
namespace LeanMathProofs.Range0451_0500.N0453
def samples : Finset (Finset (Fin 12)) := (Finset.univ : Finset (Fin 12)).powersetCard 4
def wholePairs (s : Finset (Fin 12)) : Finset (Fin 6) :=
  Finset.univ.filter (fun i => (⟨2*i.val,by omega⟩:Fin 12) ∈ s ∧ (⟨2*i.val+1,by omega⟩:Fin 12) ∈ s)
def favorable := samples.filter (fun s => (wholePairs s).card=1)
set_option maxRecDepth 10000 in
theorem sample_count : samples.card=495 := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem favorable_count : favorable.card=240 := by decide
theorem probability : (favorable.card:ℚ)/(samples.card:ℚ)=16/33 := by rw [sample_count,favorable_count]; norm_num
#print axioms sample_count
#print axioms favorable_count
#print axioms probability
end LeanMathProofs.Range0451_0500.N0453
