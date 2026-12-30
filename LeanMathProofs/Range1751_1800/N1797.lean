import Mathlib
/-! JCMCC128-11 Lemma 2.11 PDF p7: cardinality descent of height-j
nodes under ideal query-removals. Conditional on source maximum-chain
argument ensuring one top-height node removed in each nonempty step;
actual finite set removal and nontrivial witness. -/
namespace LeanMathProofs.Range1751_1800.N1797
variable {α : Type} [DecidableEq α]
def remaining (tops : Finset α) (removed : Nat → Finset α) : Nat → Finset α
| 0 => tops
| n+1 => remaining tops removed n \ removed n
theorem drop (tops : Finset α) (removed : Nat → Finset α) (n : Nat)
    (h : ∀ i<n, (remaining tops removed i).Nonempty → ∃ x ∈ remaining tops removed i, x∈removed i) :
    (remaining tops removed n).card ≤ tops.card-n := by
  induction n with
  | zero => simp [remaining]
  | succ n ih =>
    have hp := ih (fun i hi => h i (by omega))
    by_cases hn : (remaining tops removed n).Nonempty
    · obtain ⟨x,hx,hr⟩ := h n (by omega) hn
      have hs : remaining tops removed (n+1) ⊂ remaining tops removed n := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,?_⟩
        intro e
        have hm : x∈remaining tops removed (n+1) := e ▸ hx
        simp [remaining,hr] at hm
      have hc := Finset.card_lt_card hs
      omega
    · have he : remaining tops removed n = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      simp [remaining,he]
theorem exhausted (tops : Finset α) (removed : Nat → Finset α)
    (h : ∀ i<tops.card, (remaining tops removed i).Nonempty → ∃ x ∈ remaining tops removed i, x∈removed i) :
    remaining tops removed tops.card = ∅ := by
  apply Finset.card_eq_zero.mp
  have hh := drop tops removed tops.card h
  omega
theorem witness : remaining ({1,2,3} : Finset Nat) (fun n => {n+1}) 3 = ∅ := by decide
#print axioms LeanMathProofs.Range1751_1800.N1797.drop
#print axioms LeanMathProofs.Range1751_1800.N1797.exhausted
#print axioms LeanMathProofs.Range1751_1800.N1797.witness
end LeanMathProofs.Range1751_1800.N1797
