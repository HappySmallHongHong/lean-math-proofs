import Mathlib.Tactic
/-! Gupta, Kling, Yilmaz and Martinez (2009), Decomposition of the mean
squared error and NSE performance criteria, J Hydrology.
Standardized variance ratio α, correlation r and mean-error/observed
SD β; deterministic moment model, no hydrological inference. -/
namespace LeanMathProofs.Range1301_1350.N1308
noncomputable def nse (r α β : ℝ) := 2*r*α-α^2-β^2

theorem exact_gap (r α β : ℝ) : r^2-nse r α β=(α-r)^2+β^2 := by
  unfold nse; ring

theorem optimality (r α β : ℝ) : nse r α β≤r^2 := by
  rw [← sub_nonneg]
  rw [exact_gap]
  positivity

theorem equality_iff (r α β : ℝ) :
    nse r α β=r^2 ↔ α=r ∧ β=0 := by
  have h := exact_gap r α β
  constructor
  · intro he
    rw [he,sub_self] at h
    constructor
    · nlinarith [sq_nonneg β]
    · nlinarith [sq_nonneg (α-r)]
  · rintro ⟨rfl,rfl⟩; unfold nse; ring

theorem correlation_constraint {r α β : ℝ} (hr : -1≤r) (hr' : r≤1) :
    nse r α β≤1 := by
  have h := optimality r α β
  nlinarith [mul_nonneg (show 0≤1-r by linarith) (show 0≤1+r by linarith)]

theorem negative_with_perfect_correlation :
    nse 1 3 0=-3 ∧ nse 1 1 0=1 := by norm_num [nse]
#print axioms exact_gap
#print axioms optimality
#print axioms equality_iff
#print axioms correlation_constraint
#print axioms negative_with_perfect_correlation
end LeanMathProofs.Range1301_1350.N1308
