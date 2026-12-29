import Mathlib.Tactic
/-! COMC 2021 C3 all parts, physical PDF p.12 (printed p.11)
https://cms.math.ca/wp-content/uploads/2024/06/comc2021-official-solutions-en.pdf#page=12
Six digits including leading zeros. Explicit legal transition and exact count. -/
namespace LeanMathProofs.Range0851_0900.N0878
def rotate (n : ℕ) : ℕ := n/10+100000*(n%10)
inductive Step : ℕ → ℕ → Prop
  | R (n) : n≤999999 → Step n (rotate n)
  | A (n) : n+1001≤999999 → Step n (n+1001)
  | S (n) : 1001≤n → n≤999999 → Step n (n-1001)
inductive Route : ℕ → ℕ → ℕ → Prop
  | nil (n) : Route n n 0
  | cons : Route n m k → Step m p → Route n p (k+1)
theorem part_a : ∃ k, Route 202122 313233 k := by
  have h0 := Route.nil 202122
  have h1 := Route.cons h0 (Step.A 202122 (by decide))
  have h2 := Route.cons h1 (Step.R 203123 (by decide))
  have h3 := Route.cons h2 (Step.A 320312 (by decide))
  have h4 := Route.cons h3 (Step.R 321313 (by decide))
  have h5 := Route.cons h4 (Step.A 332131 (by decide))
  have h6 := Route.cons h5 (Step.R 333132 (by decide))
  have h7 := Route.cons h6 (Step.R 233313 (by decide))
  have h8 := Route.cons h7 (Step.R 323331 (by decide))
  have h9 := Route.cons h8 (Step.R 132333 (by decide))
  exact ⟨9,h9⟩
theorem part_b : Route 999999 0 8 := by
  have h0 := Route.nil 999999
  have h1 := Route.cons h0 (Step.S 999999 (by decide) (by decide))
  have h2 := Route.cons h1 (Step.R 998998 (by decide))
  have h3 := Route.cons h2 (Step.A 899899 (by decide))
  have h4 := Route.cons h3 (Step.R 900900 (by decide))
  have h5 := Route.cons h4 (Step.R 90090 (by decide))
  have h6 := Route.cons h5 (Step.A 9009 (by decide))
  have h7 := Route.cons h6 (Step.R 10010 (by decide))
  exact Route.cons h7 (Step.S 1001 (by decide) (by decide))
private theorem rotMod (n : ℕ) : 10*rotate n=n+999999*(n%10) := by
  unfold rotate
  omega
theorem stepEleven {n m : ℕ} (h : Step n m) (hn : 11∣n) : 11∣m := by
  cases h with
  | R h =>
    have he := rotMod n
    omega
  | A h => omega
  | S h h' => omega
theorem part_c {n m k : ℕ} (h : Route n m k) (hn : 11∣n) : 11∣m := by
  induction h with
  | nil => exact hn
  | cons _ h ih => exact stepEleven h ih
theorem stepThousandOne {n m : ℕ} (h : Step n m) : (1001∣n) ↔ (1001∣m) := by
  cases h with
  | R h =>
    have he := rotMod n
    omega
  | A h => omega
  | S h h' => omega
theorem invariant {n m k : ℕ} (h : Route n m k) : (1001∣n) ↔ (1001∣m) := by
  induction h with
  | nil => rfl
  | cons _ h ih => exact ih.trans (stepThousandOne h)
theorem part_d (k : ℕ) : ¬Route 112233 0 k := by
  intro h
  have hh := (invariant h).mpr (by decide)
  exact (by decide : ¬1001∣112233) hh
#print axioms part_a
#print axioms part_b
#print axioms part_c
#print axioms part_d
end LeanMathProofs.Range0851_0900.N0878
