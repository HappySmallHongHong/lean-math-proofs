import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Andrusenko, Shevchuk, Wójcik, MIA 28 (2025), 137–142,
Theorem 7, p.141, https://doi.org/10.7153/mia-2025-28-09.
The equivalence holds on a convex domain containing zero; balancedness is
unnecessary.  Independent proof by affine upper bounds on each ray. -/
namespace LeanMathProofs.Range0301_0350.N0324

open Set Filter
open scoped Topology

theorem solution {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U : Set E) (f b g : E → ℝ) (h0 : 0 ∈ U)
    (hf : ConvexOn ℝ U f) (hb : ConvexOn ℝ U b) (hg : ConvexOn ℝ U g)
    (fn : ∀ x ∈ U, 0 ≤ f x) (bn : ∀ x ∈ U, 0 ≤ b x)
    (f0 : f 0 = 1) (b0 : b 0 = 1) (g0 : g 0 = 0)
    (p : ℝ) (hp : 1 < p) :
    (∀ x ∈ U, 2 ≤ f x + b x + g x) ↔
    (∀ x ∈ U, 2 ≤ f x ^ p + b x ^ p + p * g x) := by
  constructor
  · intro h x hx
    have H (z : ℝ) (hz : 0 ≤ z) : 1 + p*(z-1) ≤ z ^ p := by
      have H := one_add_mul_self_le_rpow_one_add (s:=z-1) (by linarith : -1 ≤ z-1) hp.le
      convert H using 1; ring
    nlinarith [mul_nonneg (show 0 ≤ p by linarith) (sub_nonneg.mpr (h x hx)),H _ (fn x hx),H _ (bn x hx)]
  · intro h x hx
    let F : ℝ → ℝ := fun t => (1 + t*(f x-1)) ^ p + (1 + t*(b x-1)) ^ p + p*(t*g x)
    have F0 : F 0 = 2 := by simp [F]; norm_num
    have H (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : F 0 ≤ F t := by
      have hmem : t • x ∈ U := by
        simpa using hf.1 h0 hx (show 0 ≤ 1-t by linarith) ht (by ring : 1-t+t=1)
      have Hf := hf.2 h0 hx (show 0 ≤ 1-t by linarith) ht (by ring : 1-t+t=1)
      have Hb := hb.2 h0 hx (show 0 ≤ 1-t by linarith) ht (by ring : 1-t+t=1)
      have Hg := hg.2 h0 hx (show 0 ≤ 1-t by linarith) ht (by ring : 1-t+t=1)
      simp [f0,b0,g0,smul_eq_mul] at Hf Hb Hg
      have Ff : f (t • x) ≤ 1+t*(f x-1) := by linarith
      have Fb : b (t • x) ≤ 1+t*(b x-1) := by linarith
      have Fg : g (t • x) ≤ t*g x := by linarith
      have hf' := Real.rpow_le_rpow (fn _ hmem) Ff (show 0 ≤ p by linarith)
      have hb' := Real.rpow_le_rpow (bn _ hmem) Fb (show 0 ≤ p by linarith)
      rw [F0]
      unfold F
      linarith [h _ hmem,mul_le_mul_of_nonneg_left Fg (show 0 ≤ p by linarith)]
    have Df : HasDerivAt (fun t : ℝ => 1+t*(f x-1)) (f x-1) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (f x-1)).const_add 1
    have Db : HasDerivAt (fun t : ℝ => 1+t*(b x-1)) (b x-1) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (b x-1)).const_add 1
    have Dg : HasDerivAt (fun t : ℝ => p*(t*g x)) (p*g x) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (g x)).const_mul p
    have D : HasDerivAt F (p*(f x-1)+p*(b x-1)+p*g x) 0 := by
      simpa [F,mul_comm p] using ((Df.rpow_const (p:=p) (Or.inr hp.le)).add
        (Db.rpow_const (p:=p) (Or.inr hp.le))).add Dg
    have htend := D.tendsto_slope_zero_right
    have Hpos : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 ≤ t⁻¹ • (F (0+t)-F 0) := by
      have e1 : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t ∈ Ioi (0:ℝ) := self_mem_nhdsWithin
      have e2 : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t < 1 :=
        (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds
      filter_upwards [e1,e2] with t ht h1
      rw [zero_add,smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (H t ht.le h1.le))
    have hder := le_of_tendsto_of_tendsto tendsto_const_nhds htend Hpos
    have hp' : 0 < p := by linarith
    by_contra! hbad
    have := mul_neg_of_pos_of_neg hp' (show f x+b x+g x-2 < 0 by linarith)
    nlinarith
#print axioms solution
end LeanMathProofs.Range0301_0350.N0324
