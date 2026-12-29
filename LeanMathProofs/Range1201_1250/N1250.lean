import Mathlib.Tactic
/-! Balinski–Young, The quota method of apportionment, American
Mathematical Monthly 82 (1975), 701–730, Hamilton (Vinton)
largest remainders: allocate lower quotas, then residual seats
to the largest fractional remainders. Three-state fixed populations
5,3,1; exact natural arithmetic for the Alabama paradox. -/
namespace LeanMathProofs.Range1201_1250.N1250
def pop : Fin 3 → ℕ := ![5,3,1]
def floorQuota (n : ℕ) (i : Fin 3) : ℕ := n*pop i/9
def remQuota (n : ℕ) (i : Fin 3) : ℕ := n*pop i%9
def extra (e : Fin 3 → Bool) (i : Fin 3) : ℕ := if e i then 1 else 0
def allocation (n : ℕ) (e : Fin 3 → Bool) (i : Fin 3) : ℕ :=
  floorQuota n i+extra e i
def Valid (n : ℕ) (e : Fin 3 → Bool) : Prop :=
  (∑ i : Fin 3, allocation n e i)=n ∧
  ∀ i j, e i=true → e j=false → remQuota n j≤remQuota n i

instance (n : ℕ) (e : Fin 3 → Bool) : Decidable (Valid n e) := by
  unfold Valid; infer_instance

theorem size4_unique : ∀ e : Fin 3 → Bool, Valid 4 e ↔ e=![false,false,true] := by decide
theorem size5_unique : ∀ e : Fin 3 → Bool, Valid 5 e ↔ e=![true,true,false] := by decide

theorem not_house_monotone :
    ∃ e₄ e₅ : Fin 3 → Bool, Valid 4 e₄ ∧ Valid 5 e₅ ∧
      allocation 5 e₅ 2 < allocation 4 e₄ 2 := by
  refine ⟨![false,false,true],![true,true,false],?_⟩
  decide
#print axioms size4_unique
#print axioms size5_unique
#print axioms not_house_monotone
end LeanMathProofs.Range1201_1250.N1250
