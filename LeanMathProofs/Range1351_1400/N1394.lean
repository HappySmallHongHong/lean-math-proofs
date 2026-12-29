import Mathlib.Tactic
/-! Samuelson (1939), interaction between multiplier analysis and
acceleration principle. Constant autonomous expenditure g, consumption
lag a, accelerator b on consumption differences. -/
namespace LeanMathProofs.Range1351_1400.N1394
def step (g a b x y : ℝ) := g+a*(1+b)*y-a*b*x
def income (g a b x y : ℝ) : ℕ→ℝ
  | 0 => x
  | 1 => y
  | n+2 => step g a b (income g a b x y n) (income g a b x y (n+1))
noncomputable def fixed (g a : ℝ) := g/(1-a)

theorem stationary_iff {g a b x : ℝ} (ha : a<1) :
    step g a b x x=x ↔ x=fixed g a := by
  have hp : 0<1-a := by linarith
  unfold step fixed
  rw [eq_div_iff hp.ne']
  constructor <;> intro h <;> nlinarith only [h]

theorem recentered {g a b : ℝ} (ha : a<1) (x y : ℝ) :
    step g a b x y-fixed g a=
      step 0 a b (x-fixed g a) (y-fixed g a) := by
  have hp : 0<1-a := by linarith
  unfold step fixed
  field_simp
  ring

theorem characteristic_mode {a b r : ℝ}
    (hr : r^2=a*(1+b)*r-a*b) (n : ℕ) :
    income 0 a b 1 r n=r^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [income]
  | one => simp [income]
  | more n ih₁ ih₂ =>
    rw [income,ih₁,ih₂]
    unfold step
    rw [pow_succ,pow_succ]
    linear_combination -r^n*hr

theorem witness : income 0 (1/2) 1 1 1 2=1/2 ∧
    step 3 (1/2) 2 6 6=6 := by norm_num [income,step]
#print axioms stationary_iff
#print axioms recentered
#print axioms characteristic_mode
#print axioms witness
end LeanMathProofs.Range1351_1400.N1394
