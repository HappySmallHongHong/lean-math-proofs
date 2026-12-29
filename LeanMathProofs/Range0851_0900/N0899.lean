import Mathlib.Data.Nat.Basic
/-! CEMC Galois 2017 Q2(d). Distinct arrival times in 4:30..7:00,
total price $11.98. Complete classification of the first named
customer's possible arrival times. -/
namespace LeanMathProofs.Range0851_0900.N0899
def valid (h m : ℕ) : Prop :=
  (h=4 ∧ 30≤m ∧ m<60) ∨ ((h=5 ∨ h=6) ∧ m<60) ∨ (h=7 ∧ m=0)
def price (h m : ℕ) := 100*h+m
def elapsed (h m : ℕ) := 60*h+m
theorem answer (h m : ℕ) :
    (valid h m ∧ ∃ j k, valid j k ∧ elapsed h m≠elapsed j k ∧
      price h m+price j k=1198) ↔ (h=5 ∨ h=6) ∧ 39≤m ∧ m<60 := by
  constructor
  · rintro ⟨hh,j,k,hj,hne,htotal⟩
    unfold valid at hh hj
    unfold price elapsed at *
    rcases hh with ⟨rfl,hm,hm'⟩|⟨rfl|rfl,hm⟩|⟨rfl,rfl⟩ <;>
      rcases hj with ⟨rfl,hk,hk'⟩|⟨rfl|rfl,hk⟩|⟨rfl,rfl⟩ <;> omega
  · rintro ⟨rfl|rfl,hm,hm'⟩
    · refine ⟨Or.inr (Or.inl ⟨Or.inl rfl,hm'⟩),6,98-m,?_⟩
      unfold valid price elapsed
      omega
    · refine ⟨Or.inr (Or.inl ⟨Or.inr rfl,hm'⟩),5,98-m,?_⟩
      unfold valid price elapsed
      omega
#print axioms answer
end LeanMathProofs.Range0851_0900.N0899
