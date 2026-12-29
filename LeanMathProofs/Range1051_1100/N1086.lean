import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! Tversky and Kahneman, Advances in Prospect Theory (1992),
https://psych.fullerton.edu/mbirnbaum/teaching/psych466/articles/Tversky_Kahneman_JRU_92.pdf
mixed two-outcome prospect, reference zero, distinct normalized strictly
increasing gain/loss decision-weight functions on the unit interval. -/
noncomputable section
namespace LeanMathProofs.Range1051_1100.N1086
structure Scale where
  gain : ℝ → ℝ
  loss : ℝ → ℝ
  u : ℝ → ℝ
  gain0 : gain 0=0
  gain1 : gain 1=1
  loss0 : loss 0=0
  loss1 : loss 1=1
  gainMono : ∀ p q, 0≤p → q≤1 → p<q → gain p<gain q
  lossMono : ∀ p q, 0≤p → q≤1 → p<q → loss p<loss q
  u0 : u 0=0
  uMono : StrictMono u
def value (S : Scale) (l g p : ℝ) := S.loss p*S.u l+S.gain (1-p)*S.u g
theorem monotoneLossProbability (S : Scale) (l g p q : ℝ)
    (hl:l<0) (hg:0<g) (hp:0≤p) (hq:q≤1) (hpq:p<q) :
    value S l g q<value S l g p := by
  have h1 : S.u l<0 := by simpa [S.u0] using S.uMono hl
  have h2 : 0<S.u g := by simpa [S.u0] using S.uMono hg
  have h3 := S.lossMono p q hp hq hpq
  have h4 := S.gainMono (1-q) (1-p) (by linarith) (by linarith) (by linarith)
  exact add_lt_add (mul_lt_mul_of_neg_right h3 h1) (mul_lt_mul_of_pos_right h4 h2)
def model : Scale where
  gain p := p^2
  loss := id
  u := id
  gain0 := by norm_num
  gain1 := by norm_num
  loss0 := rfl
  loss1 := rfl
  gainMono p q hp _ h := by nlinarith [mul_pos (sub_pos.mpr h) (show 0<p+q by linarith)]
  lossMono := by intros; assumption
  u0 := rfl
  uMono := fun _ _ h => h
theorem nonNormalizedMixedWeights : model.loss (1/2)+model.gain (1/2)=3/4 := by
  norm_num [model]
theorem modelExample : value model (-2) 2 (1/2)= -1/2 := by norm_num [value,model]
#print axioms monotoneLossProbability
#print axioms model
#print axioms nonNormalizedMixedWeights
#print axioms modelExample
end LeanMathProofs.Range1051_1100.N1086
