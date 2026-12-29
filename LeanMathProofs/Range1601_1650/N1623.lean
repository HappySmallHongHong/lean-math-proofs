import Mathlib
noncomputable section
namespace LeanMathProofs.Range1601_1650.N1623

def hamann (a b c d : ℝ) := (a+d-b-c)/(a+b+c+d)
def simpleMatching (a b c d : ℝ) := (a+d)/(a+b+c+d)
theorem agreement_affine (a b c d : ℝ) (h : 0 < a+b+c+d) :
    hamann a b c d = 2*simpleMatching a b c d-1 := by
  unfold hamann simpleMatching
  field_simp [ne_of_gt h]
  ring
theorem agreement_bounds (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hn : 0 < a+b+c+d) :
    -1 ≤ hamann a b c d ∧ hamann a b c d ≤ 1 := by
  unfold hamann
  constructor
  · apply (le_div_iff₀ hn).2; linarith
  · apply (div_le_iff₀ hn).2; linarith
theorem perfect_agreement (a b c d : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hn : 0 < a+b+c+d) : hamann a b c d = 1 ↔ b=0 ∧ c=0 := by
  unfold hamann
  rw [div_eq_iff (ne_of_gt hn)]
  constructor
  · intro h; constructor <;> linarith
  · rintro ⟨rfl,rfl⟩; ring
#print axioms agreement_affine
#print axioms agreement_bounds
#print axioms perfect_agreement
end LeanMathProofs.Range1601_1650.N1623
