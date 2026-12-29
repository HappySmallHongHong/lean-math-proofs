import Mathlib.Tactic
import Mathlib.NumberTheory.Divisors
/-! CMS COMC 2012 B2, official pp.9–10.
https://cms.math.ca/wp-content/uploads/2024/06/comc2012-official-solutions-en.pdf#page=9 -/
namespace LeanMathProofs.Range1051_1100.N1052
open Finset
theorem lower (n:ℕ) (hn:0<n) (h:(2*n).divisors.card=6) :
    8≤(6*n).divisors.card := by
  have hs : (2*n).divisors⊆(6*n).divisors :=
    Nat.divisors_subset_of_dvd (by omega) ⟨3,by omega⟩
  have ha : 3*n∈(6*n).divisors :=
    Nat.mem_divisors.mpr ⟨⟨2,by omega⟩,by omega⟩
  have hb : 6*n∈(6*n).divisors := Nat.mem_divisors_self _ (by omega)
  have hna : 3*n∉(2*n).divisors := by
    intro hh
    have ht := Nat.le_of_dvd (by omega : 0<2*n) (Nat.dvd_of_mem_divisors hh)
    omega
  have hnb : 6*n∉insert (3*n) (2*n).divisors := by
    intro hh
    rcases mem_insert.mp hh with hh|hh
    · omega
    · have ht:=Nat.le_of_dvd (by omega : 0<2*n) (Nat.dvd_of_mem_divisors hh)
      omega
  have hi : insert (6*n) (insert (3*n) (2*n).divisors)⊆(6*n).divisors :=
    insert_subset_iff.mpr ⟨hb,insert_subset_iff.mpr ⟨ha,hs⟩⟩
  have hc:=card_le_card hi
  rw [card_insert_of_not_mem hnb,card_insert_of_not_mem hna,h] at hc
  omega
theorem attained : (2*9:ℕ).divisors.card=6 ∧ (6*9:ℕ).divisors.card=8 := by decide
theorem answer : (∀ n:ℕ,0<n → (2*n).divisors.card=6 → 8≤(6*n).divisors.card) ∧
    ∃ n:ℕ,0<n ∧ (2*n).divisors.card=6 ∧ (6*n).divisors.card=8 :=
  ⟨lower,⟨9,by decide,attained⟩⟩
#print axioms lower
#print axioms answer
end LeanMathProofs.Range1051_1100.N1052
