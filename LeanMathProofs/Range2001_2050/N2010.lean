import Mathlib
/- CrostonIntermittentRatio — Author forecast croston.R lines194–210 separate size/interval updates and SBA/SBJ correction
Abstract positive value and interval state, exact comparison of next ratio under two smoothing rates and SBJ vs SBA correction ordering; actual toy update. No commercial demand or forecast-performance claim.
https://raw.githubusercontent.com/robjhyndman/forecast/master/R/croston.R -/
namespace LeanMathProofs.Range2001_2050.N2010
def update (x y a:ℚ) := x+a*(y-x)
theorem forecast_switch (d p z t a b:ℚ) (hp:0<p) (hnew:0<update p t b) :
    d/p < update d z a/update p t b ↔ d*b*(t-p)<p*a*(z-d) := by
  rw [div_lt_div_iff₀ hp hnew]
  unfold update
  constructor <;> intro h <;> nlinarith
theorem positive_interval (p t b:ℚ) (hp:0<p) (ht:0<t) (hb:0≤b) (h1:b≤1) : 0<update p t b := by
  unfold update
  rcases eq_or_lt_of_le h1 with rfl|hl
  · ring_nf; exact ht
  · nlinarith [mul_pos hp (show 0<1-b by linarith),mul_nonneg hb ht.le]
theorem exact_separate_updates :
    update 2 4 (1/2)=3 ∧ update 2 6 (1/4)=3 ∧
    update 2 4 (1/2)/update 2 6 (1/4)=1 ∧
    update 2 4 (1/2)/update 2 6 (1/2)=3/4 := by norm_num [update]
theorem correction_gap (d p b:ℚ) (hd:0<d) (hp:0<p) (hb:0<b) (h1:b<1) :
    (1-b/(2-b))*d/p < (1-b/2)*d/p := by
  have hden : 0<2-b := by linarith
  have hdiv : b/2 < b/(2-b) := by
    apply (div_lt_div_iff₀ (by norm_num) hden).2
    nlinarith [sq_pos_of_ne_zero hb.ne']
  have h := mul_pos (sub_pos.mpr hdiv) hd
  apply (div_lt_div_iff_of_pos_right hp).2
  nlinarith
#print axioms forecast_switch
#print axioms positive_interval
#print axioms exact_separate_updates
#print axioms correction_gap
end LeanMathProofs.Range2001_2050.N2010
