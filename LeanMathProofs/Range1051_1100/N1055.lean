import Mathlib.Tactic
/-! CMS COMC 2013 B2, official p.6.
https://w7.cms.math.ca/Competitions/COMC/examarchive/comc2013-official-solutions-en.pdf#page=6 -/
namespace LeanMathProofs.Range1051_1100.N1055
theorem classification (a b c:ℕ) (ha:0<a) (hab:a≤b) (hbc:b≤c) :
    (25:ℚ)/84=1/(a:ℚ)+1/((a:ℚ)*b)+1/((a:ℚ)*b*c) ↔
    a=4 ∧ b=6 ∧ c=7 := by
  have hA : (0:ℚ)<a := by exact_mod_cast ha
  have hB : (0:ℚ)<b := by exact_mod_cast (by omega : 0<b)
  have hC : (0:ℚ)<c := by exact_mod_cast (by omega : 0<c)
  constructor
  · intro h
    have hamin : 4≤a := by
      by_contra! hlt
      have hr : (a:ℚ)≤3 := by exact_mod_cast (by omega : a≤3)
      have hi : (1:ℚ)/3≤1/(a:ℚ) := one_div_le_one_div_of_le hA hr
      have hp : (0:ℚ)<1/((a:ℚ)*b) := by positivity
      have hq : (0:ℚ)<1/((a:ℚ)*b*c) := by positivity
      linarith
    have hamax : a≤4 := by
      by_contra! hgt
      have hr : (5:ℚ)≤a := by exact_mod_cast (by omega : 5≤a)
      have hs : (5:ℚ)≤b := by exact_mod_cast (by omega : 5≤b)
      have ht : (5:ℚ)≤c := by exact_mod_cast (by omega : 5≤c)
      have h1 : (1:ℚ)/(a:ℚ)≤1/5 := one_div_le_one_div_of_le (by norm_num) hr
      have h2 : (1:ℚ)/((a:ℚ)*b)≤1/25 := one_div_le_one_div_of_le (by norm_num) (by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hs)])
      have h3 : (1:ℚ)/((a:ℚ)*b*c)≤1/125 := one_div_le_one_div_of_le (by norm_num) (by
        have hp : (25:ℚ)≤(a:ℚ)*b := by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hs)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr ht)])
      linarith
    have hae : a=4 := by omega
    subst a
    norm_num at h
    have he : (4:ℚ)/21=1/(b:ℚ)+1/((b:ℚ)*c) := by
      field_simp at h ⊢
      nlinarith
    have hbmin : 6≤b := by
      by_contra! hlt
      have hr : (b:ℚ)≤5 := by exact_mod_cast (by omega : b≤5)
      have hi : (1:ℚ)/5≤1/(b:ℚ) := one_div_le_one_div_of_le hB hr
      have hp : (0:ℚ)<1/((b:ℚ)*c) := by positivity
      linarith
    have hbmax : b≤6 := by
      by_contra! hgt
      have hr : (7:ℚ)≤b := by exact_mod_cast (by omega : 7≤b)
      have hs : (7:ℚ)≤c := by exact_mod_cast (by omega : 7≤c)
      have hi : (1:ℚ)/(b:ℚ)≤1/7 := one_div_le_one_div_of_le (by norm_num) hr
      have hj : (1:ℚ)/((b:ℚ)*c)≤1/49 := one_div_le_one_div_of_le (by norm_num) (by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hs)])
      linarith
    have hbe : b=6 := by omega
    subst b
    have hc : (c:ℚ)=7 := by
      field_simp at he
      linarith
    exact ⟨rfl,rfl,by exact_mod_cast hc⟩
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num
#print axioms classification
end LeanMathProofs.Range1051_1100.N1055
