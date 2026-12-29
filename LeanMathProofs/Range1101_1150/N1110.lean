import Mathlib.Tactic
/-! CMS COMC 2006 B4(a) exam p.4; official solution p.19.
https://cms.math.ca/wp-content/uploads/2024/06/comc2006-official-solutions-en.pdf#page=19
Positive integer numerator and denominator<100, exclude 3/7. -/
namespace LeanMathProofs.Range1101_1150.N1110
def dist (p q:ℤ) : ℚ := |(p:ℚ)/(q:ℚ)-3/7|
theorem dist_formula (p q:ℤ) (hq:0<q) :
    dist p q=((|7*p-3*q|:ℤ):ℚ)/(7*(q:ℚ)) := by
  have hq' : (0:ℚ)<q := by exact_mod_cast hq
  unfold dist
  have he : (p:ℚ)/(q:ℚ)-3/7=((7*p-3*q:ℤ):ℚ)/(7*(q:ℚ)) := by
    push_cast
    field_simp
    ring
  rw [he,abs_div,abs_of_pos (by positivity : 0<7*(q:ℚ))]
  norm_cast
theorem best (p q:ℤ) (_hp:0<p) (hq:0<q) (hql:q<100) (hne:(p:ℚ)/(q:ℚ)≠3/7) :
    (1:ℚ)/672≤dist p q ∧ (dist p q=1/672 ↔ p=41 ∧ q=96) := by
  have hq' : (0:ℚ)<q := by exact_mod_cast hq
  have hd : 7*p-3*q≠0 := by
    intro h
    have hr : (7*(p:ℚ)-3*(q:ℚ))=0 := by exact_mod_cast h
    apply hne
    apply (div_eq_iff (ne_of_gt hq')).2
    linarith
  have h1 : (1:ℤ)≤|7*p-3*q| := by
    by_cases hh:0≤7*p-3*q
    · rw [abs_of_nonneg hh]; omega
    · rw [abs_of_nonpos (by omega)]; omega
  have hr1 : (1:ℚ)≤((|7*p-3*q|:ℤ):ℚ) := by exact_mod_cast h1
  rw [dist_formula p q hq]
  by_cases hlow:q<96
  · have hq'':(q:ℚ)<96 := by exact_mod_cast hlow
    have hs : (1:ℚ)/672<((|7*p-3*q|:ℤ):ℚ)/(7*(q:ℚ)) :=
      (lt_div_iff₀ (by positivity)).2 (by linarith)
    refine ⟨hs.le,?_⟩
    constructor
    · intro he; linarith
    · rintro ⟨_,hqeq⟩; omega
  · by_cases hhi:96<q
    · have h2 : (2:ℤ)≤|7*p-3*q| := by
        by_cases hh:0≤7*p-3*q
        · rw [abs_of_nonneg hh]; omega
        · rw [abs_of_nonpos (by omega)]; omega
      have hr2 : (2:ℚ)≤((|7*p-3*q|:ℤ):ℚ) := by exact_mod_cast h2
      have hq'' : (q:ℚ)<100 := by exact_mod_cast hql
      have hs : (1:ℚ)/672<((|7*p-3*q|:ℤ):ℚ)/(7*(q:ℚ)) :=
        (lt_div_iff₀ (by positivity)).2 (by linarith)
      refine ⟨hs.le,?_⟩
      constructor
      · intro he; linarith
      · rintro ⟨_,hqeq⟩; omega
    · have hqeq : q=96 := by omega
      subst q
      norm_num at hr1 ⊢
      constructor
      · linarith
      · constructor
        · intro he
          have hh : |7*(p:ℚ)-288|=1 := by linarith
          have hh' : |7*p-288|=1 := by exact_mod_cast hh
          by_cases hp0:0≤7*p-288
          · rw [abs_of_nonneg hp0] at hh'; omega
          · rw [abs_of_nonpos (by omega)] at hh'; omega
        · intro h
          subst p
          norm_num
theorem witness : dist 41 96=1/672 := by norm_num [dist]
#print axioms dist_formula
#print axioms best
#print axioms witness
end LeanMathProofs.Range1101_1150.N1110
