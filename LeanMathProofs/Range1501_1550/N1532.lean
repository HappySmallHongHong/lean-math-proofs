import Mathlib

namespace LeanMathProofs.Range1501_1550.N1532

/-- Bounding the exponents before finite enumeration. -/
theorem bounds (a b : ℕ) (h : 2^a*3^b < 1000) : a < 10 ∧ b < 7 := by
  have h2 : 0 < (2:ℕ)^a := by positivity
  have h3 : 0 < (3:ℕ)^b := by positivity
  constructor
  · by_contra! ha
    have hh := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ha
    have hm := Nat.mul_le_mul_left (2^a) (show 1 ≤ 3^b by omega)
    omega
  · by_contra! hb
    have hh := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) hb
    have hm := Nat.mul_le_mul_right (3^b) (show 1 ≤ 2^a by omega)
    omega

def pairs : List (ℕ × ℕ) :=
  ((List.range 10).flatMap fun a => (List.range 7).map fun b => (a,b)).filter
    (fun (a,b) => decide (2^a*3^b < 1000))
theorem pair_member (a b : ℕ) : (a,b) ∈ pairs ↔ 2^a*3^b < 1000 := by
  simp only [pairs,List.mem_filter,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq,decide_eq_true_eq]
  constructor
  · exact And.right
  · intro h
    obtain ⟨ha,hb⟩ := bounds a b h
    exact ⟨⟨a,ha,b,hb,rfl,rfl⟩,h⟩

theorem count_pairs : pairs.length = 40 := by decide
#print axioms bounds
#print axioms count_pairs

#print axioms pair_member

end LeanMathProofs.Range1501_1550.N1532
