import Mathlib
noncomputable section
namespace LeanMathProofs.Range1601_1650.N1640

-- Intercept-only binomial logit with Jeffreys penalty, canonical score.
def score (s n p : ℝ) := s+1/2-(n+1)*p
def adjustedRate (s n : ℝ) := (s+1/2)/(n+1)
theorem unique_stationary (s n p : ℝ) (hn : 0≤n) :
    score s n p=0 ↔ p=adjustedRate s n := by
  have h : 0<n+1 := by linarith
  unfold score adjustedRate
  constructor
  · intro hs
    apply (eq_div_iff (ne_of_gt h)).2
    nlinarith only [hs]
  · intro hp
    have hh := (eq_div_iff (ne_of_gt h)).1 hp
    nlinarith only [hh]
theorem interior_and_score_direction (s n p : ℝ) (hs : 0≤s) (hsn : s≤n) :
    0<adjustedRate s n ∧ adjustedRate s n<1 ∧
    (0<score s n p ↔ p<adjustedRate s n) := by
  have hn : 0<n+1 := by linarith
  unfold score adjustedRate
  constructor
  · exact div_pos (by linarith) hn
  constructor
  · exact (div_lt_iff₀ hn).2 (by linarith)
  · rw [lt_div_iff₀ hn]
    constructor <;> intro h <;> nlinarith only [h]
-- Algebraic relation between the p-coordinate penalized log-likelihood derivative
-- and the canonical logit score, with 0<p<1 so multiplication preserves zeros.
def probabilityScore (s n p : ℝ) := (s+1/2)/p-(n-s+1/2)/(1-p)
theorem canonical_score_relation (s n p : ℝ) (hp : 0<p) (h1 : p<1) :
    p*(1-p)*probabilityScore s n p = score s n p := by
  unfold probabilityScore score
  field_simp [ne_of_gt hp,ne_of_gt (sub_pos.2 h1)]
  ring
#print axioms canonical_score_relation
#print axioms unique_stationary
#print axioms interior_and_score_direction
end LeanMathProofs.Range1601_1650.N1640
