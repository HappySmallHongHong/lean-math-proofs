import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exp
/-! Ricker (1954), Stock and recruitment. Reparameterized
positive growth r and carrying level k: x exp(r(1-x/k)).
Mathematical fixed point and one-step growth law only. -/
namespace LeanMathProofs.Range1301_1350.N1337
noncomputable def next (r k x : ℝ) := x*Real.exp (r*(1-x/k))

theorem growth {r k x : ℝ} (hr : 0<r) (hk : 0<k) (hx : 0<x) :
    x<next r k x ↔ x<k := by
  unfold next
  have he : x<x*Real.exp (r*(1-x/k)) ↔ 0<r*(1-x/k) := by
    calc
      x<x*Real.exp (r*(1-x/k)) ↔ x*1<x*Real.exp (r*(1-x/k)) := by simp
      _ ↔ 1<Real.exp (r*(1-x/k)) := mul_lt_mul_left hx
      _ ↔ 0<r*(1-x/k) := Real.one_lt_exp_iff
  rw [he,mul_pos_iff]
  constructor
  · rintro (⟨_,h'⟩|⟨h',_⟩)
    · have hd : x/k<1 := by linarith
      simpa using (div_lt_iff₀ hk).mp hd
    · linarith
  · intro h'
    left
    refine ⟨hr,?_⟩
    have hd : x/k<1 := (div_lt_iff₀ hk).2 (by simpa using h')
    linarith

theorem positive_fixed {r k x : ℝ} (hr : 0<r) (hk : 0<k) (hx : 0<x) :
    next r k x = x ↔ x=k := by
  unfold next
  constructor
  · intro he
    have he' : x*Real.exp (r*(1-x/k))=x*1 := by simpa only [mul_one] using he
    have he'' := mul_left_cancel₀ hx.ne' he'
    have he3 : Real.exp (r*(1-x/k))=Real.exp 0 := by rw [Real.exp_zero]; exact he''
    have hz := Real.exp_injective he3
    rcases mul_eq_zero.mp hz with h|h
    · linarith
    · have hd : x/k=1 := by linarith
      exact (div_eq_iff hk.ne').mp hd |>.trans (one_mul k)
  · rintro rfl
    rw [div_self hk.ne',sub_self,mul_zero,Real.exp_zero,mul_one]

theorem zero_fixed (r k : ℝ) : next r k 0=0 := by simp [next]
theorem witness : next 2 3 3=3 := by norm_num [next]
#print axioms growth
#print axioms positive_fixed
#print axioms zero_fixed
#print axioms witness
end LeanMathProofs.Range1301_1350.N1337
