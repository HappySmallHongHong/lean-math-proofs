import Mathlib.Data.Nat.Digits
import Mathlib.Tactic
namespace LeanMathProofs.Range0751_0800.N0752
def digits : List ℕ := [1,2,3,4,5,6,7,8,9]
def total (L : List (List ℕ)) := (L.map (Nat.ofDigits 10)).sum
theorem digit_bounds (l : List ℕ) (h : l.Perm digits) :
    Nat.ofDigits 10 l ≤ 999999999 ∧ 9 ∣ Nat.ofDigits 10 l := by
  have hlen : l.length=9 := by simpa [digits] using h.length_eq
  have hl : ∀ x∈l, x<10 := by
    intro x hx
    have hh := h.mem_iff.mp hx
    simp [digits] at hh
    omega
  have hb := Nat.ofDigits_lt_base_pow_length (by decide : 1<10) hl
  rw [hlen] at hb
  constructor
  · omega
  · have hs : l.sum=45 := by simpa [digits] using h.sum_eq
    rw [Nat.dvd_iff_mod_eq_zero,Nat.ofDigits_mod,Nat.ofDigits_one]
    norm_num [hs]
theorem totals_bound (L : List (List ℕ)) (h : ∀ l∈L, l.Perm digits) :
    total L ≤ L.length*999999999 ∧ 9 ∣ total L := by
  induction L with
  | nil => simp [total]
  | cons l L ih =>
    obtain ⟨hb,hd⟩ := digit_bounds l (h l (by simp))
    obtain ⟨hB,hD⟩ := ih (fun x hx => h x (by simp [hx]))
    constructor
    · simp only [total,List.map_cons,List.sum_cons,List.length_cons] at *
      omega
    · exact dvd_add hd hD
theorem impossible_nine (L : List (List ℕ)) (hlen : L.length=9)
    (h : ∀ l∈L, l.Perm digits) (hp : 0<total L) : ¬ 1000000000 ∣ total L := by
  obtain ⟨hb,hd⟩ := totals_bound L h
  rw [hlen] at hb
  intro ⟨k,hk⟩
  obtain ⟨m,hm⟩ := hd
  omega
def witness : List (List ℕ) := List.replicate 8 digits ++ [[2,3,4,5,6,7,8,9,1]]
theorem eight_possible : witness.length=9 ∧
    (∀ l∈witness, l.Perm digits) ∧ total witness=8100000000 := by
  constructor
  · decide +kernel
  constructor
  · intro l hl
    simp [witness] at hl
    rcases hl with rfl|rfl
    · exact List.Perm.refl _
    · decide +kernel
  · decide +kernel
#print axioms digit_bounds
#print axioms totals_bound
#print axioms impossible_nine
#print axioms eight_possible
end LeanMathProofs.Range0751_0800.N0752
