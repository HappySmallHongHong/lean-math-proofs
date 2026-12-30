import Mathlib

/- VasicekSpacingAffine — Learned-Miller & Fisher JMLR 4 (2003) p5 Eq(3), uses Vasicek m-spacing idea with N−m terms /N
Exact source finite positive spacings, denominator N and normalization N/m, shift (N−m)/N log a under affine scale, 3-point two-gap example. Not claim original endpoint-clamped Vasicek estimator or entropy consistency.
https://jmlr.org/papers/volume4/learned-miller03a/learned-miller03a.pdf -/

namespace LeanMathProofs.Range1751_1800.N1758
noncomputable section
open scoped BigOperators
-- Learned-Miller & Fisher (JMLR 2003) use Vasicek m-spacing
-- entropy (Eq.3); positive spacings d_i represented explicitly, N sample count.
def entropy {ι : Type*} (s : Finset ι) (N r : ℝ) (d : ι → ℝ) :=
 (∑ i ∈ s,Real.log (r*d i))/N
theorem affine_spacings {ι : Type*} (s : Finset ι) (N r a : ℝ) (d : ι → ℝ)
 (hN : 0<N) (hr : 0<r) (ha : 0<a) (hd : ∀ i∈s,0<d i) :
 entropy s N r (fun i=>a*d i)=entropy s N r d+(s.card:ℝ)/N*Real.log a := by
 have hcard : N≠0 := ne_of_gt hN
 unfold entropy
 have hsum : (∑ i ∈ s, Real.log (r*(a*d i))) =
    ∑ i ∈ s, (Real.log (r*d i)+Real.log a) := by
   apply Finset.sum_congr rfl
   intro i hi
   rw [show r*(a*d i)=(r*d i)*a by ring,Real.log_mul (mul_ne_zero (ne_of_gt hr) (ne_of_gt (hd i hi))) (ne_of_gt ha)]
 rw [hsum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
 field_simp
theorem witness : entropy ({0,1}:Finset ℕ) 3 3 (fun i=>if i=0 then 1 else 3)
 = (Real.log 3+Real.log 9)/3 := by norm_num [entropy,Finset.sum_insert]
-- JMLR equation (3): original sample count N, window m, N−m
-- positive ordered differences and normalizer N/m, not N−m.
theorem source_spacing_affine {ι : Type*} (s : Finset ι) (N m a : ℝ) (d : ι → ℝ)
 (hm : 0 < m) (hN : m < N) (ha : 0<a) (hcount : (s.card:ℝ)=N-m)
 (hd : ∀ i∈s,0<d i) :
 entropy s N (N/m) (fun i=>a*d i)=entropy s N (N/m) d+(N-m)/N*Real.log a := by
 rw [affine_spacings s N (N/m) a d (by linarith) (div_pos (by linarith) hm) ha hd,hcount]
#print axioms source_spacing_affine
#print axioms affine_spacings
#print axioms witness
end
end LeanMathProofs.Range1751_1800.N1758
