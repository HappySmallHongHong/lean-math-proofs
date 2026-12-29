import Mathlib

namespace LeanMathProofs.Range1501_1550.N1533

/-- Power of four is a power of eight precisely when its exponent is a positive multiple of three. -/
theorem power_relation (r t : ℕ) :
    (4:ℕ)^r=8^t ↔ 2*r=3*t := by
  rw [show (4:ℕ)=2^2 by decide, show (8:ℕ)=2^3 by decide, ←pow_mul, ←pow_mul]
  constructor
  · intro h
    exact (pow_right_injective₀ (show (0:ℕ)<2 by decide) (show (2:ℕ)≠1 by decide)) h
  · intro h; rw [h]

theorem bound53 (r : ℕ) : (4:ℕ)^r ≤ 2^53 ↔ r ≤ 26 := by
  rw [show (4:ℕ)=2^2 by decide,←pow_mul]
  constructor
  · intro h; have hh := (pow_le_pow_iff_right₀ (show (1:ℕ)<2 by decide)).mp h; omega
  · intro h; exact (pow_le_pow_iff_right₀ (show (1:ℕ)<2 by decide)).mpr (by omega)

def accepted : List ℕ := (List.range 27).filter (fun r => decide (0<r ∧ r%3≠0))
theorem accepted_iff (r : ℕ) : r ∈ accepted ↔ 0 < r ∧ (4:ℕ)^r ≤ 2^53 ∧ ¬ (∃ t : ℕ, 0 < t ∧ (4:ℕ)^r=8^t) := by
  simp only [accepted,List.mem_filter,List.mem_range,decide_eq_true_eq,bound53,power_relation]
  constructor
  · rintro ⟨hr,hp,hn⟩
    refine ⟨hp,by omega,?_⟩
    rintro ⟨t,ht,he⟩
    omega
  · rintro ⟨hp,hr,hn⟩
    refine ⟨by omega,hp,?_⟩
    intro h
    apply hn
    exact ⟨2*(r/3),by omega,by omega⟩
theorem count_accepted : accepted.length=18 := by decide
#print axioms power_relation
#print axioms bound53
#print axioms accepted_iff
#print axioms count_accepted

end LeanMathProofs.Range1501_1550.N1533
