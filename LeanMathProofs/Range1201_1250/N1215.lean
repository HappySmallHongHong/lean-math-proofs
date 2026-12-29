import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic
/- Sharma–Sharma–Saini, JMI15 (2021), Theorem 2.6 Eq(2.37) p75,
 DOI 10.7153/jmi-2021-15-07. Weighted finite distribution variant.
 Prove Eq(2.35) from the fourth moment of pairwise differences. -/
namespace LeanMathProofs.Range1201_1250.N1215
open scoped BigOperators
variable {ι : Type*}
noncomputable def moment (s : Finset ι) (w x : ι→ℝ) (k : ℕ) : ℝ := ∑ i∈s,w i*x i^k
theorem solution (s : Finset ι) (w x : ι→ℝ) (a b : ℝ)
    (hw : ∀ i∈s,0≤w i) (hs : ∑ i∈s,w i=1)
    (hlo : ∀ i∈s,a≤x i) (hhi : ∀ i∈s,x i≤b)
    (hab : a≤b) :
    let m := ∑ i∈s,w i*x i
    let y := fun i => x i-m
    let V := moment s w y 2
    let M := moment s w y 4
    3*V^2≤M → V≤(b-a)*Real.sqrt ((m-a)*(b-m)/6) ∧ (b-a)*Real.sqrt ((m-a)*(b-m)/6)≤(b-a)^2/(2*Real.sqrt 6) := by
  dsimp only
  intro hK
  let m := ∑ i∈s,w i*x i
  let y := fun i => x i-m
  let V := moment s w y 2
  let M := moment s w y 4
  change 3*V^2≤M at hK
  change V≤(b-a)*Real.sqrt ((m-a)*(b-m)/6) ∧ (b-a)*Real.sqrt ((m-a)*(b-m)/6)≤(b-a)^2/(2*Real.sqrt 6)
  have h1 : ∑ i∈s,w i*y i=0 := by
    dsimp [y]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul,sub_self]
  have hmlo : a≤m := calc
    a = ∑ i∈s,w i*a := by rw [← Finset.sum_mul,hs,one_mul]
    _ ≤ m := Finset.sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left (hlo i hi) (hw i hi)
  have hmhi : m≤b := calc
    m ≤ ∑ i∈s,w i*b := Finset.sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left (hhi i hi) (hw i hi)
    _ = b := by rw [← Finset.sum_mul,hs,one_mul]
  have hV : 0≤V := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hVb : V≤(m-a)*(b-m) := by
    have h : ∑ i∈s,w i*((x i-a)*(b-x i)) ≥ 0 :=
      Finset.sum_nonneg fun i hi=>mul_nonneg (hw i hi) (mul_nonneg (sub_nonneg.mpr (hlo i hi)) (sub_nonneg.mpr (hhi i hi)))
    have he : (∑ i∈s,w i*((x i-a)*(b-x i))) =
        (m-a)*(b-m)-V := by
      have hpoint : ∀ i, w i*((x i-a)*(b-x i)) =
        w i*((m-a)*(b-m)) + (b+a-2*m)*(w i*y i)-w i*y i^2 := by intro i; dsimp [y]; ring
      simp_rw [hpoint,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hs,h1]
      simp [V,moment]
    linarith
  have hpair2 : (∑ i∈s,∑ j∈s,w i*w j*(y i-y j)^2)=2*V := by
    have h : ∀ i j, w i*w j*(y i-y j)^2 =
      (w i*y i^2)*w j + w i*(w j*y j^2)-2*(w i*y i)*(w j*y j) := by intro i j; ring
    simp_rw [h]
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,hs,h1,one_mul,mul_one,zero_mul,mul_zero,sub_zero]
    dsimp [V,moment]
    ring
  have hpair4 : (∑ i∈s,∑ j∈s,w i*w j*(y i-y j)^4)=2*M+6*V^2 := by
    have h : ∀ i j,w i*w j*(y i-y j)^4 =
      (w i*y i^4)*w j+w i*(w j*y j^4)+6*(w i*y i^2)*(w j*y j^2)-
      4*(w i*y i^3)*(w j*y j)-4*(w i*y i)*(w j*y j^3) := by intro i j; ring
    simp_rw [h]
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,hs,h1,one_mul,mul_one,zero_mul,mul_zero,sub_zero]
    dsimp [V,M,moment]
    ring
  have hdiff : (∑ i∈s,∑ j∈s,w i*w j*(y i-y j)^4) ≤
      (b-a)^2*(∑ i∈s,∑ j∈s,w i*w j*(y i-y j)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hL : -(b-a) ≤ y i-y j := by dsimp [y]; linarith [hlo i hi,hhi j hj]
    have hR : y i-y j ≤ b-a := by dsimp [y]; linarith [hhi i hi,hlo j hj]
    have hsq : (y i-y j)^2 ≤ (b-a)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hR) (by linarith : 0≤b-a+(y i-y j))]
    have h := mul_le_mul_of_nonneg_left hsq (mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg (y i-y j)))
    nlinarith only [h]
  rw [hpair2,hpair4] at hdiff
  have h6 : 6*V^2≤(b-a)^2*((m-a)*(b-m)) := by
    have hh := mul_le_mul_of_nonneg_left hVb (sq_nonneg (b-a))
    nlinarith
  have hP : 0≤(m-a)*(b-m) := mul_nonneg (sub_nonneg.mpr hmlo) (sub_nonneg.mpr hmhi)
  have hwidth : 0≤b-a := sub_nonneg.mpr hab
  constructor
  · have h := Real.sq_sqrt (show 0≤(m-a)*(b-m)/6 by positivity)
    apply le_of_sq_le_sq _ (mul_nonneg hwidth (Real.sqrt_nonneg _))
    rw [mul_pow,h]
    linarith
  · have hPbound : (m-a)*(b-m)≤(b-a)^2/4 := by nlinarith [sq_nonneg (2*m-a-b)]
    have h := mul_le_mul_of_nonneg_left hPbound (sq_nonneg (b-a))
    have hroot := Real.sq_sqrt (show 0≤(m-a)*(b-m)/6 by positivity)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hroot,div_pow,mul_pow,show (Real.sqrt 6)^2=6 by norm_num]
    norm_num
    nlinarith only [h]
end LeanMathProofs.Range1201_1250.N1215
#print axioms LeanMathProofs.Range1201_1250.N1215.solution
