import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Cast.Lemmas
namespace LeanMathProofs.Range0101_0150.N0104
def reverseThree (n : ℕ) : ℕ := (n%10)*100+(n/10%10)*10+n/100
def admissible (n : ℕ) : Prop :=
    n≠reverseThree n ∧ 7∣(n+reverseThree n) ∧ (7:ℤ)∣((n:ℤ)-(reverseThree n:ℤ))
instance (n : ℕ) : Decidable (admissible n) := by unfold admissible; infer_instance
def solutions (n : ℕ) : Prop := n=168∨n=259∨n=700∨n=770∨n=861∨n=952
instance (n : ℕ) : Decidable (solutions n) := by unfold solutions; infer_instance
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2500000 in
private theorem certificate : ∀ n : Fin 1000, 100≤n.val →
    (admissible n.val ↔ solutions n.val) := by decide
theorem cruxMA389 (n m : ℕ) (hn : 100≤n) (hn' : n<1000) :
    (m=reverseThree n ∧ m≠n ∧ 7∣(n+m) ∧ (7:ℤ)∣((n:ℤ)-(m:ℤ))) ↔
    (n=168∧m=861)∨(n=259∧m=952)∨(n=700∧m=7)∨
    (n=770∧m=77)∨(n=861∧m=168)∨(n=952∧m=259) := by
  constructor
  · rintro ⟨rfl,hneq,hs,hd⟩
    have h := (certificate ⟨n,hn'⟩ hn).mp ⟨Ne.symm hneq,hs,hd⟩
    unfold solutions at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide
#print axioms cruxMA389
end LeanMathProofs.Range0101_0150.N0104
