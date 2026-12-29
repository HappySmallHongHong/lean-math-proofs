import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-!
# CIMC 2022 B3(c)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2022/2022CIMC.html
Both independently choose integer start minutes b,h in 0..59. Scooter
speed x∈(5,15), bicycle speed 15, distance 2 km. Meeting on the path
requires equal positions at some time t in both traversal intervals.
Writing u=t-h gives x(h-b)=(15-x)u and 0≤u≤8. Thus exactly nonnegative
gaps d=h-b with x(d+8)≤120 meet. For each integer d∈[0,59] there are
60-d equally likely ordered start pairs. Count these by a finite sum.
Probability 13/200 is 234/3600, equivalent to gaps 0,1,2,3 and no larger
ones, yielding 10<x≤120/11.
-/
namespace LeanMathProofs.Range0301_0350.N0339
open Finset
open scoped BigOperators
def Meet (x b h : ℝ) : Prop :=
  ∃ t : ℝ, 0≤t-b ∧ 0≤x*(t-b) ∧ x*(t-b)≤120 ∧
    0≤t-h ∧ t-h≤8 ∧ x*(t-b)=15*(t-h)

theorem meet_iff (x b h : ℝ) (hx : 0<x) (hx' : x<15) :
    Meet x b h ↔ 0≤h-b ∧ x*(h-b+8)≤120 := by
  constructor
  · rintro ⟨t,h1,h2,h3,h4,h5,he⟩
    have hrel : x*(h-b)=(15-x)*(t-h) := by linarith [he]
    have hnon := mul_nonneg (sub_nonneg.mpr hx'.le) h4
    have hgap : 0≤h-b := by
      exact nonneg_of_mul_nonneg_left (by linarith) hx
    have hbound := mul_le_mul_of_nonneg_left h5 (sub_nonneg.mpr hx'.le)
    exact ⟨hgap,by linarith⟩
  · rintro ⟨hd,hbd⟩
    let u := x*(h-b)/(15-x)
    have hn : 0<15-x := by linarith
    have hu : 0≤u := div_nonneg (mul_nonneg hx.le hd) hn.le
    have hu8 : u≤8 := (div_le_iff₀ hn).mpr (by linarith)
    have hrel : (15-x)*u=x*(h-b) := by
      dsimp [u]
      field_simp [ne_of_gt hn]
    refine ⟨h+u,by linarith,?_,?_,by linarith,by linarith,?_⟩
    · apply mul_nonneg hx.le
      linarith
    · linarith [hrel]
    · linarith [hrel]

noncomputable def count (x : ℝ) : ℕ := by
  classical
  exact ∑ d ∈ range 60, if x*((d:ℝ)+8)≤120 then 60-d else 0
def gapCount (j : ℕ) : ℕ :=
  ∑ d ∈ range 60, if d≤j then 60-d else 0

theorem count_2 : gapCount 2=177 := by decide
theorem count_3 : gapCount 3=234 := by decide
theorem count_4 : gapCount 4=290 := by decide

private theorem pointwise_lower (x : ℝ) (hx : x≤10) (d : ℕ) :
    (if d≤4 then 60-d else 0) ≤ (if x*((d:ℝ)+8)≤120 then 60-d else 0) := by
  classical
  by_cases hd : d≤4
  · have hdn : (0:ℝ)≤(d:ℝ)+8 := by positivity
    have hm : x*((d:ℝ)+8)≤10*((d:ℝ)+8) := mul_le_mul_of_nonneg_right hx hdn
    have hd' : (d:ℝ)≤4 := by exact_mod_cast hd
    have hm' : x*((d:ℝ)+8)≤120 := by linarith only [hm,hd']
    simp [hd,hm']
  · simp [hd]

private theorem pointwise_upper (x : ℝ) (hx : 120/11<x) (d : ℕ) :
    (if x*((d:ℝ)+8)≤120 then 60-d else 0) ≤ (if d≤2 then 60-d else 0) := by
  classical
  by_cases hd : d≤2
  · by_cases hh : x*((d:ℝ)+8)≤120 <;> simp [hd,hh]
  · have hx0 : 0≤x := by linarith
    have hd' : (3:ℝ)≤d := by exact_mod_cast (show 3≤d by omega)
    have hdn : (11:ℝ)≤(d:ℝ)+8 := by linarith only [hd']
    have hm : x*11≤x*((d:ℝ)+8) := mul_le_mul_of_nonneg_left hdn hx0
    have hm' : ¬x*((d:ℝ)+8)≤120 := by linarith only [hm,hx]
    simp [hd,hm']

private theorem pointwise_exact (x : ℝ) (hl : 10<x) (hu : x≤120/11) (d : ℕ) :
    (if x*((d:ℝ)+8)≤120 then 60-d else 0) = (if d≤3 then 60-d else 0) := by
  classical
  by_cases hd : d≤3
  · have hd' : (d:ℝ)≤3 := by exact_mod_cast hd
    have hdn : (0:ℝ)≤(d:ℝ)+8 := by positivity
    have hm : x*((d:ℝ)+8)≤(120/11)*((d:ℝ)+8) := mul_le_mul_of_nonneg_right hu hdn
    have hm' : x*((d:ℝ)+8)≤120 := by linarith only [hm,hd']
    simp [hd,hm']
  · have hx0 : 0≤x := by linarith
    have hd' : (4:ℝ)≤d := by exact_mod_cast (show 4≤d by omega)
    have hdn : (12:ℝ)≤(d:ℝ)+8 := by linarith only [hd']
    have hm : x*12≤x*((d:ℝ)+8) := mul_le_mul_of_nonneg_left hdn hx0
    have hm' : ¬x*((d:ℝ)+8)≤120 := by linarith only [hm,hl]
    simp [hd,hm']

theorem count_iff (x : ℝ) (_hx : 5<x) (_hx' : x<15) :
    count x=234 ↔ 10<x ∧ x≤120/11 := by
  classical
  constructor
  · intro he
    have hl : 10<x := by
      by_contra! hn
      have hle : gapCount 4≤count x := Finset.sum_le_sum
        (fun d _ => pointwise_lower x hn d)
      rw [count_4,he] at hle
      omega
    have hu : x≤120/11 := by
      by_contra! hn
      have hle : count x≤gapCount 2 := Finset.sum_le_sum
        (fun d _ => pointwise_upper x hn d)
      rw [he,count_2] at hle
      omega
    exact ⟨hl,hu⟩
  · rintro ⟨hl,hu⟩
    have heq : count x=gapCount 3 := Finset.sum_congr rfl
      (fun d _ => pointwise_exact x hl hu d)
    rw [heq,count_3]

theorem speed_range (x : ℝ) (hx : 5<x) (hx' : x<15) :
    (count x:ℝ)/3600=13/200 ↔ 10<x ∧ x≤120/11 := by
  have he : ((count x:ℝ)/3600=13/200) ↔ count x=234 := by
    constructor
    · intro h
      have h' : (count x:ℝ)=234 := by linarith
      exact_mod_cast h'
    · intro h
      rw [h]; norm_num
  rw [he,count_iff x hx hx']
#print axioms meet_iff
#print axioms count_iff
#print axioms speed_range
end LeanMathProofs.Range0301_0350.N0339
