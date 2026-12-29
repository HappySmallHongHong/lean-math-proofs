import Mathlib.Tactic
/-! Goodwin–Lawton (1999), On the asymmetry of symmetric MAPE.
Positive-actual and positive-forecast domain of one point error
2|a-f|/(a+f). Equal additive deviations have unequal penalties. -/
namespace LeanMathProofs.Range1301_1350.N1305
noncomputable def error (a f : ℝ) := 2*|a-f|/(a+f)

theorem symmetry (a f : ℝ) : error a f=error f a := by
  unfold error
  rw [abs_sub_comm,add_comm a f]

theorem range {a f : ℝ} (ha : 0<a) (hf : 0<f) :
    0≤error a f ∧ error a f<2 := by
  have h : 0<a+f := by positivity
  unfold error
  constructor
  · positivity
  · rw [div_lt_iff₀ h]
    by_cases h' : 0≤a-f
    · rw [abs_of_nonneg h']; linarith
    · rw [abs_of_neg (lt_of_not_ge h')]; linarith

theorem equal_deviation_gap {a d : ℝ} (hd : 0<d) (ha : d<a) :
    error a (a-d)-error a (a+d)=4*d^2/(4*a^2-d^2) := by
  have h₁ : 0<2*a-d := by linarith
  have h₂ : 0<2*a+d := by linarith
  have h₃ : 0<4*a^2-d^2 := by nlinarith [mul_pos h₁ h₂]
  have h₄ : a-(a-d)=d := by ring
  have h₅ : a-(a+d)=-d := by ring
  unfold error
  rw [h₄,h₅,abs_of_pos hd,abs_of_neg (neg_neg_of_pos hd),neg_neg]
  have h₆ : a+(a-d)≠0 := by linarith
  have h₇ : a+(a+d)≠0 := by linarith
  field_simp
  ring

theorem over_under {a d : ℝ} (hd : 0<d) (ha : d<a) :
    error a (a+d)<error a (a-d) := by
  have hp : 0<4*a^2-d^2 := by nlinarith [mul_pos (show 0<2*a-d by linarith) (show 0<2*a+d by linarith)]
  have h := equal_deviation_gap hd ha
  have h' : 0<4*d^2/(4*a^2-d^2) := by positivity
  linarith

theorem witness : error 100 80=2/9 ∧ error 100 120=2/11 := by norm_num [error]
#print axioms symmetry
#print axioms range
#print axioms equal_deviation_gap
#print axioms over_under
#print axioms witness
end LeanMathProofs.Range1301_1350.N1305
