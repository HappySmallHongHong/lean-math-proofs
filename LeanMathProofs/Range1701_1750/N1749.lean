import Mathlib

/- BDSVarianceTwo — SAS/ETS 13.1 AUTOREG Testing, BDS independence test correlation integral and sigma squared displayed formula; Brock et al 1996 original DOI
Embedding dimension m=2 collapses variance polynomial to 4(k-c²)², zero iff k=c²; actual four observations 0,0,1,1 yield pair c=1/3, triple k=0, positive variance. No independence testing conclusion.
https://support.sas.com/documentation/cdl/en/etsug/66840/HTML/default/etsug_autoreg_details28.htm -/

namespace LeanMathProofs.Range1701_1750.N1749
noncomputable section
-- Brock–Dechert–Scheinkman variance formula at embedding dimension m=2.
-- c = scalar correlation integral, k = average over triples of two-neighbor products.
def variance (c k : ℝ) := 4*(k^2+2*k*c^2+c^4-4*k*c^2)
theorem factorization (c k : ℝ) : variance c k=4*(k-c^2)^2 := by unfold variance; ring
theorem vanish_iff (c k : ℝ) : variance c k=0 ↔ k=c^2 := by
  rw [factorization]; constructor
  · intro h
    have : (k-c^2)^2=0 := by linarith
    have h' : k-c^2=0 := by nlinarith
    linarith
  · intro h; rw [h]; ring
def indicator (x y : ℝ) := if |x-y|<1/2 then (1:ℝ) else 0
def scalar4 (a b c d : ℝ) := (indicator a b+indicator a c+indicator a d+indicator b c+indicator b d+indicator c d)/6
def triple (a b c : ℝ) := (indicator a b*indicator b c+indicator a c*indicator c b+indicator a b*indicator a c)/3
def triple4 (a b c d : ℝ) := (triple a b c+triple a b d+triple a c d+triple b c d)/4
theorem finite_sample_witness :
 scalar4 0 0 1 1=1/3 ∧ triple4 0 0 1 1=0 ∧ variance (scalar4 0 0 1 1) (triple4 0 0 1 1)=4/81 := by
  norm_num [scalar4,triple4,triple,indicator,variance,abs_of_nonneg,abs_of_nonpos]
#print axioms factorization
#print axioms vanish_iff
#print axioms finite_sample_witness
end
end LeanMathProofs.Range1701_1750.N1749
