import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
/- DOI 10.7153/mia-2024-27-32, Corollary 3 Eq.(17), p.478. -/
namespace LeanMathProofs.Range0451_0500.N0452
open Real Set Finset
open scoped BigOperators
theorem solution {ι : Type*} [Fintype ι] (w x : ι→ℝ)
    {a b r s : ℝ} (ha : 0<a) (hab : a≤b) (hr : r≠0)
    (hx : ∀ i,a≤x i∧x i≤b) (hw : ∀ i,0≤w i) (hws : ∑ i,w i=1) :
    |(∑ i,w i*(x i)^s)-(∑ i,w i*(x i)^r)^(s/r)| ≤
      |s/r| *max (a^(s-r)) (b^(s-r))*(∑ i,w i* |(x i)^r-(∑ j,w j*(x j)^r)|) := by
  let v (i : ι) := (x i)^r
  let m := min (a^r) (b^r)
  let M := max (a^r) (b^r)
  let y := ∑ i,w i*v i
  let p := s/r
  let C := |p| *max (a^(s-r)) (b^(s-r))
  have hb := ha.trans_le hab
  have hm : 0<m := lt_min (rpow_pos_of_pos ha _) (rpow_pos_of_pos hb _)
  have hM : 0<M := (rpow_pos_of_pos ha _).trans_le (le_max_left _ _)
  have hv (i : ι) : v i∈Set.Icc m M := by
    by_cases h : 0≤r
    · exact ⟨(min_le_left _ _).trans (rpow_le_rpow ha.le (hx i).1 h),
          (rpow_le_rpow (ha.le.trans (hx i).1) (hx i).2 h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (rpow_le_rpow_of_nonpos (ha.trans_le (hx i).1) (hx i).2 (le_of_not_ge h)),
          (rpow_le_rpow_of_nonpos ha (hx i).1 (le_of_not_ge h)).trans (le_max_left _ _)⟩
  have hy : y∈Set.Icc m M := by
    have hl := sum_le_sum (s := (univ : Finset ι)) fun i _=>mul_le_mul_of_nonneg_left (hv i).1 (hw i)
    have hu := sum_le_sum (s := (univ : Finset ι)) fun i _=>mul_le_mul_of_nonneg_left (hv i).2 (hw i)
    rw [← sum_mul,hws,one_mul] at hl hu
    exact ⟨hl,hu⟩
  have ep : r*(p-1)=s-r := by dsimp [p]; field_simp [hr]
  have hA : (a^r)^(p-1)=a^(s-r) := by rw [← rpow_mul ha.le,ep]
  have hB : (b^r)^(p-1)=b^(s-r) := by rw [← rpow_mul hb.le,ep]
  have hbound (z : ℝ) (hz : z∈Set.Icc m M) : z^(p-1)≤max (a^(s-r)) (b^(s-r)) := by
    have hp : 0<z := hm.trans_le hz.1
    by_cases h : 0≤p-1
    · have hh := rpow_le_rpow hp.le hz.2 h
      rcases le_total (a^r) (b^r) with H|H
      · dsimp [M] at hh; rw [max_eq_right H,hB] at hh; exact hh.trans (le_max_right _ _)
      · dsimp [M] at hh; rw [max_eq_left H,hA] at hh; exact hh.trans (le_max_left _ _)
    · have hh := rpow_le_rpow_of_nonpos hm hz.1 (le_of_not_ge h)
      rcases le_total (a^r) (b^r) with H|H
      · dsimp [m] at hh; rw [min_eq_left H,hA] at hh; exact hh.trans (le_max_left _ _)
      · dsimp [m] at hh; rw [min_eq_right H,hB] at hh; exact hh.trans (le_max_right _ _)
  have hL (i : ι) : |(v i)^p-y^p| ≤C* |v i-y| := by
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z : ℝ=>z^p) (f' := fun z=>p*z^(p-1)) (s := Set.Icc m M) (C := C)
      (fun z hz=>(hasDerivAt_rpow_const (Or.inl (hm.trans_le hz.1).ne')).hasDerivWithinAt)
      (fun z hz=>by rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (rpow_nonneg (hm.le.trans hz.1) _)]; exact mul_le_mul_of_nonneg_left (hbound z hz) (abs_nonneg _))
      (convex_Icc _ _) hy (hv i)
    simpa only [Real.norm_eq_abs] using H
  have he (i : ι) : (v i)^p=(x i)^s := by
    unfold v
    rw [← rpow_mul (ha.le.trans (hx i).1)]
    congr 1
    dsimp [p]
    field_simp
  change |(∑ i,w i*(x i)^s)-y^p| ≤C*(∑ i,w i* |v i-y|)
  have hsum : (∑ i,w i*((v i)^p-y^p))=(∑ i,w i*(x i)^s)-y^p := by
    simp only [mul_sub,sum_sub_distrib,he,← sum_mul,hws,one_mul]
  rw [← hsum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have H := sum_le_sum (s := (univ : Finset ι)) fun i _=>mul_le_mul_of_nonneg_left (hL i) (hw i)
  calc
    (∑ i, |w i*((v i)^p-y^p)|) = ∑ i,w i* |(v i)^p-y^p| := by
      apply sum_congr rfl; intro i _; rw [abs_mul,abs_of_nonneg (hw i)]
    _ ≤ ∑ i,w i*(C* |v i-y|) := H
    _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro i _; ring
#print axioms solution
end LeanMathProofs.Range0451_0500.N0452
