import Mathlib

/- ConwayMaxwellPoissonAdjacent — Shmueli et al 2005 JRSS C, p129 Eq(1),(2),(3)
Unnormalized mass λ^k/(k!)^ν for integer ν≥1 subfamily, adjacent ratio/order exact; ν=2,λ=4 gives two equal modal adjacent masses and subsequent decline. No infinite normalization/convergence theorem.
https://ics.uci.edu/~johnsong/papers/Shmueli%20et.%20al%20-%20A%20Useful%20Distribution%20for%20Fitting%20Discrete%20Data%20%28revival%20of%20the%20Conway-Maxwell-Poisson%20distribution%29.pdf -/

namespace LeanMathProofs.Range1751_1800.N1764
noncomputable section
-- Conway–Maxwell–Poisson unnormalized mass; integer dispersion ν>0 is
-- a genuine subfamily of positive real ν. Normalization cancels in ratios.
def weight (lam : ℝ) (ν k : ℕ) := lam^k/((k.factorial:ℝ)^ν)
theorem adjacent (lam : ℝ) (ν k : ℕ) :
 weight lam ν (k+1)=weight lam ν k * (lam/((k:ℝ)+1)^ν) := by
 unfold weight
 rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_pow,pow_succ]
 ring
theorem adjacent_order (lam : ℝ) (ν k : ℕ) (hlam : 0 < lam) :
 weight lam ν k≤weight lam ν (k+1) ↔ ((k:ℝ)+1)^ν≤lam := by
 have hf : 0<(k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
 have hw : 0<weight lam ν k := by unfold weight; positivity
 have hp : 0<((k:ℝ)+1)^ν := by positivity
 rw [adjacent]
 constructor
 · intro h
   have h' : 1≤lam/((k:ℝ)+1)^ν := by
    by_contra! hn
    have hh := mul_lt_mul_of_pos_left hn hw
    linarith
   simpa only [one_mul] using (le_div_iff₀ hp).mp h'
 · intro h
   have hh : 1 ≤ lam/((k:ℝ)+1)^ν := by
     apply (le_div_iff₀ hp).2
     simpa only [one_mul] using h
   nlinarith [mul_nonneg (le_of_lt hw) (sub_nonneg.mpr hh)]
theorem mode_witness :
 weight 4 2 0=1 ∧ weight 4 2 1=4 ∧ weight 4 2 2=4 ∧ weight 4 2 3=16/9 := by
 norm_num [weight,Nat.factorial_succ]
#print axioms adjacent
#print axioms adjacent_order
#print axioms mode_witness
end
end LeanMathProofs.Range1751_1800.N1764
