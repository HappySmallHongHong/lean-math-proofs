import Mathlib

/- ClercConstrictionFactor — Clerc & Kennedy 2002 IEEE TEC6, §IV type1 constriction and φ>4; source PDF p12 reformulation
Scalar κ=1, φ>4 exact χ∈(0,1) and reciprocal-root polynomial, nonzero rational witness φ=9/2, χ=1/2. No stochastic swarm convergence theorem.
https://iasei.org/pkucil/docs/20190117151846014665.pdf -/

namespace LeanMathProofs.Range1751_1800.N1756
noncomputable section
-- Clerc–Kennedy type 1 constriction coefficient for phi>4, kappa=1.
def chi (φ : ℝ) := 2/|2-φ-Real.sqrt (φ*(φ-4))|
theorem positive_form (φ : ℝ) (h : 4<φ) :
 chi φ=2/(φ-2+Real.sqrt (φ*(φ-4))) := by
 have hh := Real.sqrt_nonneg (φ*(φ-4))
 unfold chi
 rw [abs_of_neg (by linarith : 2-φ-Real.sqrt (φ*(φ-4))<0)]
 congr 1; ring
theorem factor_interval (φ : ℝ) (h : 4<φ) : 0<chi φ ∧ chi φ<1 := by
 have hs := Real.sqrt_nonneg (φ*(φ-4))
 have hd : 0<φ-2+Real.sqrt (φ*(φ-4)) := by linarith
 rw [positive_form φ h]
 constructor
 · exact div_pos (by norm_num) hd
 · exact (div_lt_iff₀ hd).2 (by linarith)
theorem characteristic_identity (φ : ℝ) (h : 4<φ) :
 (chi φ)^2-(φ-2)*chi φ+1=0 := by
 have hx : 0≤φ*(φ-4) := mul_nonneg (by linarith) (by linarith)
 have hs := Real.sq_sqrt hx
 let d:=φ-2+Real.sqrt (φ*(φ-4))
 have hd : d≠0 := by
   dsimp [d]
   have := Real.sqrt_nonneg (φ*(φ-4)); intro he; linarith
 rw [positive_form φ h]
 change (2/d)^2-(φ-2)*(2/d)+1=0
 field_simp [hd]
 dsimp [d]
 nlinarith
theorem witness : chi (9/2)=1/2 := by
 have h : Real.sqrt ((9/2:ℝ)*(9/2-4))=3/2 := by norm_num [show (9/2:ℝ)*(9/2-4)= (3/2)^2 by norm_num,Real.sqrt_sq_eq_abs]
 norm_num [chi,h,abs_of_nonpos]
#print axioms positive_form
#print axioms factor_interval
#print axioms characteristic_identity
#print axioms witness
end
end LeanMathProofs.Range1751_1800.N1756
