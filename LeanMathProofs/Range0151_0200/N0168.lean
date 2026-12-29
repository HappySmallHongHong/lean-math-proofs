import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
/-!
# Euclid 2015 Q8(a)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2015/2015EuclidContest.html
The intersection x-coordinates of y=x²/k-5 and x²+y²=25 satisfy
x=0 or x²=k(10-k). Thus three distinct intersections correspond precisely
to a positive root x and its negative, with third point (0,-5).
Their triangle area is x*(x²/k) (base 2x and height x²/k).
-/
namespace LeanMathProofs.Range0151_0200.N0168
theorem horizontal_roots (k x : ℝ) (hk : 0<k) :
    x^2+(x^2/k-5)^2=25 ↔ x=0 ∨ x^2=k*(10-k) := by
  have hkn := ne_of_gt hk
  constructor
  · intro he
    field_simp [hkn] at he
    have hf : x^2*(x^2-k*(10-k))=0 := by nlinarith only [he]
    rcases mul_eq_zero.mp hf with hf | hf
    · left
      exact pow_eq_zero hf
    · right
      linarith
  · rintro (rfl|he)
    · norm_num
    · field_simp [hkn]
      linear_combination x^2*he

def Config (k m : ℕ) (x : ℝ) : Prop :=
  0<k ∧ 0<x ∧ x^2+(x^2/(k:ℝ)-5)^2=25 ∧
  (m:ℝ)=x*(x^2/(k:ℝ))

private theorem square_between (m n : ℕ) (v : ℝ)
    (h₁ : (n:ℝ)^2<v) (h₂ : v<((n:ℝ)+1)^2)
    (he : (m:ℝ)^2=v) : False := by
  by_cases hmn : m≤n
  · have hm : (m:ℝ)≤(n:ℝ) := by exact_mod_cast hmn
    have h' := mul_nonneg (sub_nonneg.mpr hm) (add_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg m) : (0:ℝ)≤(n:ℝ)+(m:ℝ))
    nlinarith only [h',he,h₁]
  · have hm : n+1≤m := by omega
    have hm' : (n:ℝ)+1≤(m:ℝ) := by exact_mod_cast hm
    have h' := mul_nonneg (sub_nonneg.mpr hm') (show 0≤(m:ℝ)+((n:ℝ)+1) by positivity)
    nlinarith only [h',he,h₂]

theorem possible_parameters (k : ℕ) :
    (∃ m x, Config k m x) ↔ k=1 ∨ k=2 ∨ k=5 ∨ k=8 ∨ k=9 := by
  constructor
  · rintro ⟨m,x,hk,hxp,hc,hm⟩
    have hkR : (0:ℝ)<k := by exact_mod_cast hk
    have hsq := ((horizontal_roots (k:ℝ) x hkR).mp hc).resolve_left (ne_of_gt hxp)
    have hkltR : (k:ℝ)<10 := by
      by_contra! hn
      have hnon := mul_nonpos_of_nonneg_of_nonpos hkR.le
        (sub_nonpos.mpr hn)
      nlinarith [sq_pos_of_pos hxp]
    have hklt : k<10 := by exact_mod_cast hkltR
    have harea : (m:ℝ)=x*(10-(k:ℝ)) := by
      rw [hm,hsq]
      have hdiv : (k:ℝ)*(10-(k:ℝ))/(k:ℝ)=10-(k:ℝ) := by
        field_simp [ne_of_gt hkR]
      rw [hdiv]
    have hm2 : (m:ℝ)^2=(k:ℝ)*(10-(k:ℝ))^3 := by
      rw [harea]
      calc
        _=x^2*(10-(k:ℝ))^2 := by ring
        _=_ := by rw [hsq]; ring
    have h3 : k≠3 := by
      intro h; subst k; norm_num at hm2
      exact square_between m 32 1029 (by norm_num) (by norm_num) hm2
    have h4 : k≠4 := by
      intro h; subst k; norm_num at hm2
      exact square_between m 29 864 (by norm_num) (by norm_num) hm2
    have h6 : k≠6 := by
      intro h; subst k; norm_num at hm2
      exact square_between m 19 384 (by norm_num) (by norm_num) hm2
    have h7 : k≠7 := by
      intro h; subst k; norm_num at hm2
      exact square_between m 13 189 (by norm_num) (by norm_num) hm2
    omega
  · rintro (rfl|rfl|rfl|rfl|rfl)
    · exact ⟨27,3,by norm_num [Config]⟩
    · exact ⟨32,4,by norm_num [Config]⟩
    · exact ⟨25,5,by norm_num [Config]⟩
    · exact ⟨8,4,by norm_num [Config]⟩
    · exact ⟨3,3,by norm_num [Config]⟩
#print axioms horizontal_roots
#print axioms possible_parameters
end LeanMathProofs.Range0151_0200.N0168
