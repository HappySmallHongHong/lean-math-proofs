import Mathlib

/- CMS CLMC2026 B4. Two rows formed from labels 1–6: both products even in 18/20 equally likely top-row subsets.
   Exact top-row 3-subsets; each corresponds to 3!·3! ordered placements. Explicit parity-product bridge. -/

namespace LeanMathProofs.Range1601_1650.N1645
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def rows : Finset (Finset (Fin 6)) := Finset.univ.powerset.filter (fun s => s.card=3)
def good (s : Finset (Fin 6)) : Prop :=
  (∃ i ∈ s, (i.val+1)%2=0) ∧ (∃ i ∈ Finset.univ \ s, (i.val+1)%2=0)
instance (s : Finset (Fin 6)) : Decidable (good s) := by unfold good; infer_instance
theorem counts : rows.card=20 ∧ (rows.filter good).card=18 := by decide
theorem probability : ((rows.filter good).card:ℚ)/rows.card=9/10 := by rw [counts.1,counts.2]; norm_num


theorem parity_bridge : ∀ s ∈ rows, good s ↔
    (∏ i ∈ s, (i.val+1))%2=0 ∧ (∏ i ∈ Finset.univ \ s, (i.val+1))%2=0 := by decide

#print axioms parity_bridge
#print axioms counts
#print axioms probability
end LeanMathProofs.Range1601_1650.N1645
