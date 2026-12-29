import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-!
# CIMC 2020 B2(b)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2020/2020CIMC.html
Tank C initially holds 31·4·4=496 cm³, drains at 2 cm³/sec after a
2-sec delay, and cannot go below zero. Inverted pyramid D fills at
1 cm³/sec up to its capacity (20²·10)/3. The volume at depth h is
(2h)²h/3 by similarity and the square pyramid formula. Model all
regimes with max/min; prove the equal-volume event and depth.
-/
namespace LeanMathProofs.Range0401_0450.N0408
noncomputable def tankC (t : ℝ) : ℝ :=
  if t≤2 then 496 else max 0 (500-2*t)
noncomputable def tankD (t : ℝ) : ℝ := min t (4000/3)
def Config (t h : ℝ) : Prop :=
  0≤t ∧ 0≤h ∧ h≤10 ∧ tankC t=tankD t ∧ 4*h^3/3=tankD t
theorem equal_volume_depth (t h : ℝ) (hc : Config t h) : t=500/3 ∧ h=5 := by
  rcases hc with ⟨ht,hh,hh',he,hvol⟩
  have ht' : t=500/3 := by
    by_cases h2 : t≤2
    · have hcap : t≤4000/3 := by linarith
      simp [tankC,tankD,h2,min_eq_left hcap] at he
      linarith
    · by_cases h250 : t≤250
      · have hz : 0≤500-2*t := by linarith
        have hcap : t≤4000/3 := by linarith
        simp [tankC,tankD,h2,max_eq_right hz,min_eq_left hcap] at he
        linarith
      · have hz : 500-2*t≤0 := by linarith
        have hpos : 0<min t (4000/3) := lt_min (by linarith) (by norm_num)
        simp [tankC,tankD,h2,max_eq_left hz] at he
        linarith
  rw [ht'] at hvol
  have hv : 4*h^3/3=500/3 := by simpa [tankD,min_eq_left (by norm_num : (500/3:ℝ)≤4000/3)] using hvol
  have hf : (h-5)*(h^2+5*h+25)=0 := by nlinarith only [hv]
  have hp : 0<h^2+5*h+25 := by nlinarith [sq_nonneg h]
  exact ⟨ht',sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (ne_of_gt hp))⟩
theorem attainable : Config (500/3) 5 := by norm_num [Config,tankC,tankD]
#print axioms equal_volume_depth
#print axioms attainable
end LeanMathProofs.Range0401_0450.N0408
