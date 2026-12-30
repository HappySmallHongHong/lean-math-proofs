import Mathlib
namespace LeanMathProofs.Range1701_1750.N1706
/- Freeman–Tukey original unscaled binomial double arcsine formula,
Lin and Xu (2020), Eq (1). Fixed n complement/monotonicity and exact
same-proportion sample-size dependence, not a clinical inference. -/
noncomputable def transform (a n : ℝ) : ℝ :=
  Real.arcsin (Real.sqrt (a/(n+1))) + Real.arcsin (Real.sqrt ((a+1)/(n+1)))

theorem complement_root (x : ℝ) (hx : 0≤x) :
    Real.arcsin (Real.sqrt (1-x))=Real.pi/2-Real.arcsin (Real.sqrt x) := by
  rw [← Real.arccos_eq_pi_div_two_sub_arcsin,
    Real.arccos_eq_arcsin (Real.sqrt_nonneg x),Real.sq_sqrt hx]

theorem complement (a n : ℝ) (hn : 0<n) (ha : 0≤a) :
    transform (n-a) n = Real.pi-transform a n := by
  have h : n+1≠0 := by positivity
  have h1 : (n-a)/(n+1)=1-(a+1)/(n+1) := by field_simp [h]
  have h2 : (n-a+1)/(n+1)=1-a/(n+1) := by field_simp [h]; ring
  unfold transform
  rw [h1,h2,complement_root _ (by positivity),complement_root _ (by positivity)]
  ring

theorem valid_complement (a n : ℝ) (hn : 0<n) (ha : 0≤a) (han : a≤n) :
    0 ≤ n-a ∧ n-a ≤ n ∧ transform (n-a) n = Real.pi-transform a n := by
  exact ⟨sub_nonneg.mpr han,sub_le_self _ ha,complement a n hn ha⟩

theorem strict_monotonicity (a b n : ℝ) (hn : 0<n) (ha : 0≤a)
    (hab : a<b) (hbn : b≤n) : transform a n < transform b n := by
  have hd : 0<n+1 := by linarith
  have h1 : a/(n+1)<b/(n+1) := div_lt_div_of_pos_right hab hd
  have h2 : (a+1)/(n+1)<(b+1)/(n+1) := div_lt_div_of_pos_right (by linarith) hd
  have hs1 : Real.sqrt (a/(n+1))<Real.sqrt (b/(n+1)) :=
    Real.sqrt_lt_sqrt (by positivity) h1
  have hs2 : Real.sqrt ((a+1)/(n+1))<Real.sqrt ((b+1)/(n+1)) :=
    Real.sqrt_lt_sqrt (by positivity) h2
  have hb1 : Real.sqrt (b/(n+1))≤1 := by
    calc
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt ((div_le_iff₀ hd).mpr (by linarith))
      _ = 1 := Real.sqrt_one
  have hb2 : Real.sqrt ((b+1)/(n+1))≤1 := by
    calc
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt ((div_le_iff₀ hd).mpr (by linarith))
      _ = 1 := Real.sqrt_one
  unfold transform
  exact add_lt_add (Real.arcsin_lt_arcsin (by linarith [Real.sqrt_nonneg (a/(n+1))]) hs1 hb1)
    (Real.arcsin_lt_arcsin (by linarith [Real.sqrt_nonneg ((a+1)/(n+1))]) hs2 hb2)

theorem zero_proportion_size_dependence :
    transform 0 1=Real.pi/4 ∧ transform 0 3=Real.pi/6 := by
  have hpi := Real.pi_pos
  have hs : Real.sqrt (1/2)=Real.sqrt 2/2 := by
    have h1 := Real.sq_sqrt (by norm_num : 0≤(1/2:ℝ))
    have h2 := Real.sq_sqrt (by norm_num : 0≤(2:ℝ))
    have hn1 := Real.sqrt_nonneg (1/2:ℝ)
    have hn2 := Real.sqrt_nonneg (2:ℝ)
    nlinarith [sq_nonneg (Real.sqrt (1/2)-Real.sqrt 2/2)]
  have hquarter : Real.arcsin (Real.sqrt (1/2))=Real.pi/4 := by
    rw [hs,←Real.sin_pi_div_four,Real.arcsin_sin] <;> linarith
  have hsixth : Real.arcsin (Real.sqrt (1/4))=Real.pi/6 := by
    rw [show (1/4:ℝ)=(1/2)^2 by norm_num,Real.sqrt_sq (by norm_num),
      ←Real.sin_pi_div_six,Real.arcsin_sin] <;> linarith
  constructor
  · unfold transform
    rw [zero_div,Real.sqrt_zero,Real.arcsin_zero,zero_add,show (0+1:ℝ)/(1+1)=1/2 by norm_num,hquarter]
  · unfold transform
    rw [zero_div,Real.sqrt_zero,Real.arcsin_zero,zero_add,show (0+1:ℝ)/(3+1)=1/4 by norm_num,hsixth]

#print axioms complement_root
#print axioms complement
#print axioms valid_complement
#print axioms strict_monotonicity
#print axioms zero_proportion_size_dependence
end LeanMathProofs.Range1701_1750.N1706
