import Mathlib.Tactic
/-! Ezekiel (1938), The Cobweb Theorem, linear demand d−b*p_t,
lagged supply s+c*p_(t−1). Market clearing, positive slopes b,c. -/
namespace LeanMathProofs.Range1351_1400.N1362
noncomputable def next (d s b c p : ℝ) := (d-s-c*p)/b
noncomputable def eqPrice (d s b c : ℝ) := (d-s)/(b+c)
noncomputable def price (d s b c p₀ : ℝ) : ℕ→ℝ
  | 0 => p₀
  | n+1 => next d s b c (price d s b c p₀ n)

theorem market_clearing {d s b c p q : ℝ} (hb : 0<b) :
    d-b*q=s+c*p ↔ q=next d s b c p := by
  unfold next
  rw [eq_div_iff hb.ne']
  constructor <;> intro h <;> linarith

theorem difference {d s b c p : ℝ} (hb : 0<b) (hc : 0<c) :
    next d s b c p-eqPrice d s b c=(-c/b)*(p-eqPrice d s b c) := by
  have hp : 0<b+c := by positivity
  unfold next eqPrice
  field_simp
  ring

theorem price_deviation {d s b c p₀ : ℝ} (hb : 0<b) (hc : 0<c) (n : ℕ) :
    price d s b c p₀ n-eqPrice d s b c=
      (-c/b)^n*(p₀-eqPrice d s b c) := by
  induction n with
  | zero => simp [price]
  | succ n ih =>
    rw [price,difference hb hc,ih,pow_succ]
    ring

theorem one_step_contraction {d s b c p : ℝ} (hb : 0<b) (hc : 0<c) (hcb : c<b)
    (hne : p≠eqPrice d s b c) :
    |next d s b c p-eqPrice d s b c| < |p-eqPrice d s b c| := by
  rw [difference hb hc,abs_mul,abs_div,abs_neg,abs_of_pos hc,abs_of_pos hb]
  have h : c/b<1 := (div_lt_iff₀ hb).2 (by linarith)
  have hp : 0 < |p-eqPrice d s b c| := abs_pos.mpr (sub_ne_zero.mpr hne)
  nlinarith [mul_pos (sub_pos.mpr h) hp]

theorem witness : eqPrice 9 0 2 1=3 ∧ price 9 0 2 1 1 1=4 := by norm_num [eqPrice,price,next]
#print axioms market_clearing
#print axioms difference
#print axioms price_deviation
#print axioms one_step_contraction
#print axioms witness
end LeanMathProofs.Range1351_1400.N1362
