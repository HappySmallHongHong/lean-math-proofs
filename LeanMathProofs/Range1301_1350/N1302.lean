import Mathlib.Tactic
/-! Distance magic labeling (sigma labeling), ordinary cycle model:
every vertex has equal sum of its two neighbor labels; positive
labels 1..n, injective on cycle. Cycle iff n=4 for n≥3. -/
namespace LeanMathProofs.Range1301_1350.N1302
def Magic (n : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i, f (i+n)=f i) ∧
  (∀ i<n, 1≤f i ∧ f i≤n) ∧
  (∀ i<n, ∀ j<n, f i=f j → i=j) ∧
  (∃ c, ∀ i, f i+f (i+2)=c)

theorem cycle_obstruction {n : ℕ} (hn : 3≤n) {f : ℕ → ℕ}
    (hf : Magic n f) : n=4 := by
  obtain ⟨hp,_,hi,c,hc⟩ := hf
  have heq : f 0=f 4 := by
    have h₀ := hc 0
    have h₂ := hc 2
    norm_num at h₀ h₂
    omega
  by_contra hn'
  by_cases h₅ : 5≤n
  · have h := hi 0 (by omega) 4 (by omega) heq
    omega
  · have hn3 : n=3 := by omega
    subst n
    have h := hp 1
    norm_num at h
    have h' := hi 0 (by decide) 1 (by decide) (heq.trans h)
    omega

def fourLabels (i : ℕ) := if i%4=0 then 1 else if i%4=1 then 2 else if i%4=2 then 4 else 3

theorem four_cycle_model : Magic 4 fourLabels := by
  unfold Magic
  refine ⟨?_,?_,?_,5,?_⟩
  · intro i
    unfold fourLabels
    rw [Nat.add_mod]; simp
  · intro i hi
    unfold fourLabels
    split_ifs <;> omega
  · intro i hi j hj he
    unfold fourLabels at he
    split_ifs at he <;> omega
  · intro i
    unfold fourLabels
    split_ifs <;> omega

theorem classification (n : ℕ) (hn : 3≤n) :
    (∃ f, Magic n f) ↔ n=4 := by
  constructor
  · rintro ⟨f,hf⟩; exact cycle_obstruction hn hf
  · rintro rfl; exact ⟨fourLabels,four_cycle_model⟩
#print axioms cycle_obstruction
#print axioms four_cycle_model
#print axioms classification
end LeanMathProofs.Range1301_1350.N1302
