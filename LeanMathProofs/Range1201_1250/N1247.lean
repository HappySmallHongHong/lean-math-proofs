import Mathlib.Tactic

/-! DeGroot, Reaching a Consensus, JASA 69 (1974), pp.118–121,
DOI 10.1080/01621459.1974.10480137. Two-agent row-stochastic update:
each agent retains 1-a or 1-b and gives the remaining weight to the other.
Theorems concern the deterministic point-estimate version. -/
namespace LeanMathProofs.Range1201_1250.N1247
def Valid (a b : ℝ) : Prop := 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1
noncomputable def step (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((1-a)*p.1+a*p.2,b*p.1+(1-b)*p.2)

theorem weighted_invariant (a b : ℝ) (p : ℝ × ℝ) :
    b*(step a b p).1+a*(step a b p).2=b*p.1+a*p.2 := by
  simp [step]; ring

theorem gap_iterate (a b : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    ((step a b)^[n] p).1-((step a b)^[n] p).2=(1-a-b)^n*(p.1-p.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      change (1-a)*((step a b)^[n] p).1+a*((step a b)^[n] p).2 -
        (b*((step a b)^[n] p).1+(1-b)*((step a b)^[n] p).2) = _
      calc
        _ = (1-a-b)*(((step a b)^[n] p).1-((step a b)^[n] p).2) := by ring
        _ = _ := by rw [ih]; ring

theorem nontrivial_model : Valid (1/3 : ℝ) (1/2) ∧
    step (1/3) (1/2) (0,1)=(1/3,1/2) := by
  constructor <;> norm_num [Valid, step]
#print axioms weighted_invariant
#print axioms gap_iterate
#print axioms nontrivial_model
end LeanMathProofs.Range1201_1250.N1247
