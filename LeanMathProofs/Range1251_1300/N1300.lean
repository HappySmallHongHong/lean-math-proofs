import Mathlib.Tactic
/-! Deffuant, Neau, Amblard and Weisbuch (2000), Mixing beliefs
among interacting agents. Inclusive confidence bound version in
Scientific Reports (2018), equations 1–2. Two agents; repeated
interaction of the same pair, μ∈(0,1/2]. -/
namespace LeanMathProofs.Range1251_1300.N1300
noncomputable def step (d μ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if |p.1-p.2|≤d then (p.1+μ*(p.2-p.1),p.2+μ*(p.1-p.2)) else p

theorem mean_invariant (d μ : ℝ) (p : ℝ × ℝ) :
    (step d μ p).1+(step d μ p).2=p.1+p.2 := by
  unfold step
  split_ifs <;> simp; ring

theorem outside_frozen {d μ : ℝ} {p : ℝ×ℝ} (h : d < |p.1-p.2|) :
    step d μ p=p := by simp [step, not_le.mpr h]

theorem inside_exact_gap {d μ : ℝ} {p : ℝ×ℝ} (h : |p.1-p.2|≤d)
    (hμ : μ≤1/2) :
    |(step d μ p).1-(step d μ p).2|=(1-2*μ)*|p.1-p.2| := by
  have hp : 0≤1-2*μ := by linarith
  unfold step
  rw [if_pos h]
  change |p.1+μ*(p.2-p.1)-(p.2+μ*(p.1-p.2))|=_
  have he : p.1+μ*(p.2-p.1)-(p.2+μ*(p.1-p.2))=(1-2*μ)*(p.1-p.2) := by ring
  rw [he, abs_mul, abs_of_nonneg hp]

theorem remains_inside {d μ : ℝ} {p : ℝ×ℝ} (h : |p.1-p.2|≤d)
    (hμ : 0≤μ) (hμ' : μ≤1/2) :
    |(step d μ p).1-(step d μ p).2|≤d := by
  rw [inside_exact_gap h hμ']
  nlinarith [mul_nonneg hμ (abs_nonneg (p.1-p.2))]

theorem witness : step 1 (1/4) (0,1)=(1/4,3/4) ∧
    step (1/2) (1/4) (0,1)=(0,1) := by norm_num [step]
#print axioms mean_invariant
#print axioms outside_frozen
#print axioms inside_exact_gap
#print axioms remains_inside
#print axioms witness
end LeanMathProofs.Range1251_1300.N1300
