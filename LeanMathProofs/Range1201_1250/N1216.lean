import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic
/- Sharma–Sharma–Saini, JMI15 (2021), Theorem 2.3 Eq(2.10), p71,
DOI 10.7153/jmi-2021-15-07. Works in any real normed vector space, hence in ℂ. -/
namespace LeanMathProofs.Range1201_1250.N1216
open scoped BigOperators
variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable def avg (s : Finset ι) (f : ι → E) := (s.card : ℝ)⁻¹ • ∑ i ∈ s, f i
noncomputable def variance (s : Finset ι) (f : ι → E) := (∑ i ∈ s, ‖f i-avg s f‖^2)/(s.card:ℝ)
omit [DecidableEq ι] [NormedSpace ℝ E] in
private theorem sum_bound (s : Finset ι) (f : ι → E) :
    ‖∑ i ∈ s, f i‖^2 ≤ (s.card:ℝ)*∑ i ∈ s, ‖f i‖^2 := by
  have h := norm_sum_le s f
  have h1 : 0≤∑ i∈s,‖f i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h2 : (∑ i∈s, ‖f i‖)^2 ≤ (s.card:ℝ)*∑ i∈s, ‖f i‖^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖f i‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans h2
omit [DecidableEq ι] in
private theorem sum_center (s : Finset ι) (f : ι → E) (m : E) :
    ∑ i ∈ s, (f i-m) = (s.card:ℝ) • (avg s f-m) := by
  by_cases hs : s.card=0
  · have h0 := Finset.card_eq_zero.mp hs
    simp [h0,avg]
  have hne : (s.card:ℝ)≠0 := by exact_mod_cast hs
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  simp [avg,smul_sub,smul_smul,hne]

theorem solution (S U : Finset ι) (hSU : S⊆U) (hS : S.Nonempty) (f : ι → E) :
    ‖avg S f-avg U f‖^2 ≤ ((U.card:ℝ)-S.card)/(S.card:ℝ)*variance U f := by
  let T := U\S
  let z := fun i => f i-avg U f
  let r : ℝ := S.card
  let s : ℝ := T.card
  let n : ℝ := U.card
  have hr : 0<r := by dsimp [r]; exact_mod_cast hS.card_pos
  have hs : 0≤s := by positivity
  have hU : U.Nonempty := hS.mono hSU
  have hn : 0<n := by dsimp [n]; exact_mod_cast hU.card_pos
  have hcard : r+s=n := by
    have hh := Finset.card_sdiff_add_card_eq_card hSU
    dsimp [r,s,n,T]
    exact_mod_cast (by omega : S.card+(U\S).card=U.card)
  have hzS : ∑ i∈S, z i = r • (avg S f-avg U f) := sum_center S f _
  have hzU : ∑ i∈U, z i = 0 := by rw [show (∑ i∈U,z i)=(U.card:ℝ) • (avg U f-avg U f) from sum_center U f _,sub_self,smul_zero]
  have hpart (g : ι→E) : (∑ i∈T,g i)+(∑ i∈S,g i)=∑ i∈U,g i :=
    Finset.sum_sdiff hSU
  have hneg : ∑ i∈T,z i = -(∑ i∈S,z i) := by
    apply eq_neg_of_add_eq_zero_left
    exact (hpart z).trans hzU
  let d := ‖avg S f-avg U f‖^2
  let A := ∑ i∈S, ‖z i‖^2
  let B := ∑ i∈T, ‖z i‖^2
  have hA := sum_bound S z
  have hB := sum_bound T z
  rw [hzS,norm_smul,Real.norm_of_nonneg hr.le,mul_pow] at hA
  rw [hneg,norm_neg,hzS,norm_smul,Real.norm_of_nonneg hr.le,mul_pow] at hB
  change r^2*d≤r*A at hA
  change r^2*d≤s*B at hB
  have hA' : r*d≤A := by
    apply le_of_mul_le_mul_left _ hr
    nlinarith only [hA]
  have hC : B+A=∑ i∈U, ‖z i‖^2 := Finset.sum_sdiff hSU
  have h1 := mul_le_mul_of_nonneg_left hA' hs
  have h2 : r*n*d ≤ s*(A+B) := by nlinarith only [h1,hB,hcard,congrArg (fun x:ℝ=>r*x*d) hcard]
  change d ≤ (n-r)/r*((∑ i∈U, ‖z i‖^2)/n)
  rw [← hC,← show s=n-r by linarith]
  have h3 : d ≤ s*(B+A)/(r*n) := by
    apply (le_div_iff₀ (mul_pos hr hn)).mpr
    nlinarith only [h2]
  convert h3 using 1
  field_simp
end LeanMathProofs.Range1201_1250.N1216
#print axioms LeanMathProofs.Range1201_1250.N1216.solution
