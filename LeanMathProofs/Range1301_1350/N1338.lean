import Mathlib.Tactic
/-! Roth and Erev (1995), learning in extensive-form games;
basic propensity model, probability proportional to propensity;
positive reinforcement added only to chosen action, no decay or
experimentation. Two actions under repeated identical reward. -/
namespace LeanMathProofs.Range1301_1350.N1338
noncomputable def probability (a b : ℝ) := a/(a+b)
def update (r : ℝ) : ℕ → ℝ → ℝ
  | 0,a => a
  | n+1,a => update r n a+r

theorem update_closed (r a : ℝ) (n : ℕ) : update r n a=a+n*r := by
  induction n with
  | zero => simp [update]
  | succ n ih =>
    rw [update,ih,Nat.cast_succ]
    ring

theorem increment {a b r : ℝ} (ha : 0<a) (hb : 0<b) (hr : 0≤r) :
    probability (a+r) b-probability a b =
      r*b/((a+b)*(a+b+r)) := by
  have h₁ : 0<a+b := by positivity
  have h₂ : 0<a+b+r := by positivity
  have h₃ : 0<a+r+b := by positivity
  unfold probability
  field_simp
  ring

theorem reward_increases {a b r : ℝ} (ha : 0<a) (hb : 0<b) (hr : 0<r) :
    probability a b<probability (a+r) b := by
  have h := increment ha hb hr.le
  have h' : 0<r*b/((a+b)*(a+b+r)) := by positivity
  linarith

theorem remaining_probability {a b r : ℝ} (ha : 0<a) (hb : 0<b) (hr : 0≤r) (n : ℕ) :
    1-probability (update r n a) b=b/(a+b+n*r) := by
  rw [update_closed]
  have h₁ : 0<a+b+n*r := by positivity
  have h₂ : 0<a+n*r+b := by positivity
  unfold probability
  have hEq : a+n*r+b=a+b+n*r := by ring
  rw [hEq]
  field_simp [ne_of_gt h₁]

theorem witness : probability (update 2 3 1) 1=7/8 := by norm_num [probability,update]
#print axioms update_closed
#print axioms increment
#print axioms reward_increases
#print axioms remaining_probability
#print axioms witness
end LeanMathProofs.Range1301_1350.N1338
