import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-!
Tóth, Filip, Svitek, Vaclavíková, Characterization of Monotone Sequences
of Positive Numbers Prescribed by Means, Mathematics 13 (2025), 696.
DOI: 10.3390/math13050696.
Theorem 2(i), precisely its arbitrary positive real exponent sum bound
and geometric domination (Eq. 2 of its proof). Zero-based indexing.
https://pdfs.semanticscholar.org/7c78/0a2b916554ac8edb374202b2dbbf5fc995a6.pdf#page=6
The geometric lower bound on the mean suffices for this conclusion;
no separate convergence-exponent/limsup claim is made here.
-/
noncomputable section
namespace LeanMathProofs.Range1151_1200.N1157
theorem geometricDomination (a : ℕ→ℝ) (ha:∀ n,0<a n)
    (hconc:∀ n,a n*a (n+2)≤(a (n+1))^2) :
    ∀ n, a n≤a 0*(a 1/a 0)^n := by
  have ratios : ∀ n,a (n+1)/a n≤a 1/a 0 := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      apply le_trans _ ih
      apply (div_le_div_iff₀ (ha (n+1)) (ha n)).2
      nlinarith [hconc n]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : a (n+1)≤(a 1/a 0)*a n := (div_le_iff₀ (ha n)).1 (ratios n)
    rw [pow_succ]
    calc
      a (n+1) ≤ (a 1/a 0)*a n := hs
      _ ≤ (a 1/a 0)*(a 0*(a 1/a 0)^n) :=
        mul_le_mul_of_nonneg_left ih (div_nonneg (ha 1).le (ha 0).le)
      _ = a 0*((a 1/a 0)^n*(a 1/a 0)) := by ring
theorem sumBound (K : ℝ→ℝ→ℝ) (a : ℕ→ℝ) (ha:∀n,0<a n)
    (hmean:∀ x y,0<x→0<y→Real.sqrt (x*y)≤K x y)
    (hseq:∀n, a (n+1)=K (a n) (a (n+2))) (hdec:a 1<a 0)
    (α : ℝ) (hα:0<α) :
    Summable (fun n=>a n^α) ∧
    (∑' n : ℕ, a n^α)≤a 0^(2*α)/(a 0^α-a 1^α) := by
  have hc : ∀ n,a n*a (n+2)≤(a (n+1))^2 := by
    intro n
    have hp := hmean (a n) (a (n+2)) (ha n) (ha (n+2))
    rw [←hseq n] at hp
    have hs:= Real.sq_sqrt (mul_nonneg (ha n).le (ha (n+2)).le)
    nlinarith [mul_nonneg (sub_nonneg.mpr hp)
        (add_nonneg (ha (n+1)).le (Real.sqrt_nonneg (a n*a (n+2))))]
  let q := a 1/a 0
  have hq : 0<q := div_pos (ha 1) (ha 0)
  have hq1 : q<1 := (div_lt_one (ha 0)).2 hdec
  have hqα0 : 0≤q^α := Real.rpow_nonneg hq.le _
  have hqα1 : q^α<1 := by
    simpa using Real.rpow_lt_rpow hq.le hq1 hα
  have hpow : ∀ n : ℕ, a n^α≤a 0^α*(q^α)^n := by
    intro n
    have H := Real.rpow_le_rpow (ha n).le (geometricDomination a ha hc n) hα.le
    rw [Real.mul_rpow (ha 0).le (pow_nonneg hq.le _)] at H
    have hs : (q^n)^α=(q^α)^n := by
      rw [←Real.rpow_natCast q n,←Real.rpow_mul hq.le, mul_comm (n:ℝ) α,
        Real.rpow_mul hq.le,Real.rpow_natCast]
    simpa [q,hs] using H
  have hsumg : Summable (fun n:ℕ=>a 0^α*(q^α)^n) :=
    (summable_geometric_of_lt_one hqα0 hqα1).mul_left _
  have hsuma : Summable (fun n=>a n^α) :=
    hsumg.of_nonneg_of_le (fun n=>Real.rpow_nonneg (ha n).le _) hpow
  refine ⟨hsuma,?_⟩
  calc
    (∑' n:ℕ, a n^α) ≤ ∑' n:ℕ, a 0^α*(q^α)^n := hsuma.tsum_le_tsum hpow hsumg
    _ = a 0^α*(1-q^α)⁻¹ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hqα0 hqα1]
    _ = a 0^(2*α)/(a 0^α-a 1^α) := by
      have haα : 0<a 0^α := Real.rpow_pos_of_pos (ha 0) _
      have hd : 0<a 0^α-a 1^α := sub_pos.mpr (Real.rpow_lt_rpow (ha 1).le hdec hα)
      have hr : q^α=a 1^α/a 0^α := Real.div_rpow (ha 1).le (ha 0).le α
      rw [hr,show 2*α=α+α by ring,Real.rpow_add (ha 0)]
      have hsub : 1-a 1^α/a 0^α=(a 0^α-a 1^α)/a 0^α := by field_simp [haα.ne']
      rw [hsub]
      field_simp [haα.ne',hd.ne']
#print axioms geometricDomination
#print axioms sumBound
end LeanMathProofs.Range1151_1200.N1157
