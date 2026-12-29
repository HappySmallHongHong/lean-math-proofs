import Mathlib.Tactic
/-! Haldane–Anscombe continuity correction adds 1/2 to all cells
prior to computing odds ratio. Here consider symmetric 2×2 tables
with two counts a on diagonal, b off diagonal, generalized positive h.
No inferential or bias correction claim. -/
namespace LeanMathProofs.Range1301_1350.N1309
noncomputable def odds (a b : ℝ) := (a/b)^2
noncomputable def corrected (a b h : ℝ) := ((a+h)/(b+h))^2

theorem shrinks_above_one {a b h : ℝ} (hb : 0<b) (ha : b<a) (hh : 0<h) :
    1<corrected a b h ∧ corrected a b h<odds a b := by
  have hden : 0<b+h := by positivity
  have ha' : 0<a := lt_trans hb ha
  have h₁ : 1<(a+h)/(b+h) := (lt_div_iff₀ hden).2 (by linarith)
  have h₂ : (a+h)/(b+h)<a/b := by
    apply (div_lt_div_iff₀ hden hb).2
    nlinarith [mul_pos hh (sub_pos.mpr ha)]
  unfold corrected odds
  constructor
  · nlinarith [sq_nonneg ((a+h)/(b+h)-1)]
  · nlinarith [mul_pos (sub_pos.mpr h₂) (show 0<a/b+(a+h)/(b+h) by linarith)]

theorem preserves_null {a h : ℝ} (ha : 0≤a) (hh : 0<h) :
    corrected a a h=1 := by
  have hp : 0<a+h := by positivity
  simp [corrected,div_self hp.ne']

theorem finite_at_zero {a h : ℝ} (ha : 0<a) (hh : 0<h) :
    corrected a 0 h>1 := by
  unfold corrected
  simp only [zero_add]
  have ht : 1<(a+h)/h := (lt_div_iff₀ hh).2 (by linarith)
  nlinarith [sq_nonneg ((a+h)/h-1)]

theorem witness : corrected 2 0 (1/2)=25 ∧ corrected 3 1 (1/2)=49/9 := by norm_num [corrected]
#print axioms shrinks_above_one
#print axioms preserves_null
#print axioms finite_at_zero
#print axioms witness
end LeanMathProofs.Range1301_1350.N1309
