import Mathlib.Tactic
open scoped BigOperators
namespace Aczel2020VarianceEndpointCorrection
/-- Mathematics 8(4), 574, Theorem 7, Eq. 27, is false for sample (1,2).
The endpoint extrema are attained and after removing each extremal value the
remaining extremum is the other value. -/
theorem explicit_counterexample :
    let q : ℝ := 1
    let Q : ℝ := 2
    let q' : ℝ := 2
    let Q' : ℝ := 1
    let μ := (q+Q)/2
    let variance := ((q-μ)^2+(Q-μ)^2)/2
    variance > (Q-μ)*(μ-q)-max ((q'-q)*(Q-μ)) ((Q-Q')*(μ-q)) := by
  norm_num
/-- Corrected endpoint-exclusion bounds, allowing normalized nonnegative
weights. The gap is the weighted mean of (Q−x)(x−q), as in Theorem 6.
The false replacement in Theorem 7 is repaired by omitting the endpoint
at which the factor vanishes. -/
theorem corrected_gap {ι : Type*} (s : Finset ι) (x w : ι→ℝ) (q Q q' Q' : ℝ)
    (hw : ∀ i∈s,0≤w i)
    (hx : ∀ i∈s,q≤x i ∧ x i≤Q)
    (hlo : ∀ i∈s,x i≠q → q'≤x i)
    (hhi : ∀ i∈s,x i≠Q → x i≤Q') :
    max ((q'-q)*(∑ i∈s, w i*(if x i=q then 0 else Q-x i)))
        ((Q-Q')*(∑ i∈s, w i*(if x i=Q then 0 else x i-q))) ≤
        ∑ i∈s,w i*((Q-x i)*(x i-q)) := by
  classical
  apply max_le
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    by_cases h : x i=q
    · simp [h]
    · simp only [if_neg h]
      have hh := mul_le_mul_of_nonneg_left (sub_le_sub_right (hlo i hi h) q) (sub_nonneg.mpr (hx i hi).2)
      calc
        _ = w i*((Q-x i)*(q'-q)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hh (hw i hi)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    by_cases h : x i=Q
    · simp [h]
    · simp only [if_neg h]
      have hh := mul_le_mul_of_nonneg_right (sub_le_sub_left (hhi i hi h) Q) (sub_nonneg.mpr (hx i hi).1)
      calc
        _ = w i*((Q-Q')*(x i-q)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hh (hw i hi)
/-- Explicit equivalence of the gap and the usual variance expression. -/
theorem gap_identity {ι : Type*} (s : Finset ι) (x w : ι→ℝ) (q Q : ℝ)
    (hw : ∑ i∈s,w i=1) :
    let μ := ∑ i∈s,w i*x i
    let variance := ∑ i∈s,w i*(x i-μ)^2
    (Q-μ)*(μ-q)-variance = ∑ i∈s,w i*((Q-x i)*(x i-q)) := by
  dsimp
  let μ := ∑ i∈s,w i*x i
  change (Q-μ)*(μ-q)-(∑ i∈s,w i*(x i-μ)^2) = _
  have h : (∑ i∈s,w i*(x i-μ)^2) =
      (∑ i∈s,w i*x i^2)-2*μ*μ+μ^2 := by
    calc
      _ = ∑ i∈s,(w i*x i^2 - (2*μ)*(w i*x i)+μ^2*w i) :=
        Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,hw]
        change _ -2*μ*μ + μ^2*1 = _
        ring
  rw [h]
  have h' : (∑ i∈s,w i*((Q-x i)*(x i-q))) =
      (Q+q)*μ-(∑ i∈s,w i*x i^2)-Q*q := by
    calc
      _ = ∑ i∈s,((Q+q)*(w i*x i)-w i*x i^2-(Q*q)*w i) :=
        Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by
        rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,hw]
        change _ - _ - Q*q*1 = _
        ring
  rw [h']; ring
#print axioms explicit_counterexample
#print axioms corrected_gap
#print axioms gap_identity
end Aczel2020VarianceEndpointCorrection
