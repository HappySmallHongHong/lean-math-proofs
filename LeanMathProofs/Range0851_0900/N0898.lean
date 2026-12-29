import Mathlib.Data.Nat.Basic
/-! CEMC Galois 2017 Q2(c). Arrival times represented by hours and
minutes, price in cents 100*h+m, elapsed minutes 60*h+m. Two customers
arrive together; third strictly later. The valid window is 4:30..7:00. -/
namespace LeanMathProofs.Range0851_0900.N0898
def valid (h m : ℕ) : Prop :=
  (h=4 ∧ 30≤m ∧ m<60) ∨ ((h=5 ∨ h=6) ∧ m<60) ∨ (h=7 ∧ m=0)
def price (h m : ℕ) := 100*h+m
def elapsed (h m : ℕ) := 60*h+m
theorem minimum (h m j k : ℕ) (hh : valid h m) (hj : valid j k)
    (hbefore : elapsed h m<elapsed j k)
    (htotal : 2*price h m+price j k=1855) : 619≤price j k := by
  unfold valid at hh hj
  unfold price elapsed at *
  rcases hh with ⟨rfl,hm,hm'⟩|⟨rfl|rfl,hm⟩|⟨rfl,rfl⟩ <;>
    rcases hj with ⟨rfl,hk,hk'⟩|⟨rfl|rfl,hk⟩|⟨rfl,rfl⟩ <;> omega
theorem attainable : ∃ h m j k : ℕ, valid h m ∧ valid j k ∧
    elapsed h m<elapsed j k ∧ 2*price h m+price j k=1855 ∧ price j k=619 :=
  ⟨6,18,6,19,by unfold valid; decide,by unfold valid; decide,by decide,by decide,by decide⟩
#print axioms minimum
#print axioms attainable
end LeanMathProofs.Range0851_0900.N0898
