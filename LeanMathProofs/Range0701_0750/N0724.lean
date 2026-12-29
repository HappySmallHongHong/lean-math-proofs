import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! CEMC 2025 Hypatia Q3(b). For slope m, integer roots v>w of
x²+(m−7)x+84=0 are the abscissae of the distinct intersections.
The given area formula is (v−w)^3/6. -/
namespace LeanMathProofs.Range0701_0750.N0724
def valid (m : ℝ) (v w : ℤ) : Prop :=
  w<v ∧ (v:ℝ)^2+(m-7)*v+84=0 ∧ (w:ℝ)^2+(m-7)*w+84=0

theorem sum_prod {m : ℝ} {v w : ℤ} (h : valid m v w) :
    m=7-((v:ℝ)+w) ∧ v*w=84 := by
  obtain ⟨hl,hv,hw⟩ := h
  have hlR : (w:ℝ)<v := by exact_mod_cast hl
  have hp : ((v:ℝ)-w)*((v:ℝ)+w+m-7)=0 := by nlinarith
  have hs : m=7-((v:ℝ)+w) := by rcases mul_eq_zero.mp hp with he|he <;> linarith
  have hh : (v:ℝ)*(w:ℝ)=84 := by
    rw [hs] at hv
    nlinarith
  exact ⟨hs,by exact_mod_cast hh⟩

theorem min_gap (v w : ℤ) (hl : w<v) (hp : v*w=84) : 5≤v-w := by
  by_contra hn
  have hd : 1≤v-w ∧ v-w≤4 := by omega
  have hs : (v+w)^2=(v-w)^2+336 := by nlinarith
  have hdsq : (v-w)^2≤16 := by
    nlinarith [mul_nonneg (show 0≤4-(v-w) by omega) (show 0≤4+(v-w) by omega)]
  have hslo : 336≤(v+w)^2 := by nlinarith [sq_nonneg (v-w)]
  have hshi : (v+w)^2≤352 := by linarith
  have hpos : v+w≤18 ∨ 19≤v+w := by omega
  have hneg : -18≤v+w ∨ v+w≤ -19 := by omega
  rcases hpos with h|h
  · rcases hneg with j|j
    · nlinarith [mul_nonneg (show 0≤18-(v+w) by omega) (show 0≤18+(v+w) by omega)]
    · nlinarith [mul_nonneg (show 0≤ -19-(v+w) by omega) (show 0≤ -19+( -(v+w)) by omega)]
  · nlinarith [mul_nonneg (show 0≤v+w-19 by omega) (show 0≤v+w+19 by omega)]
-- optimal gap equivalently optimal area by strictly increasing cube on positive numbers.
theorem minimum_slopes (m : ℝ) :
    (∃ v w : ℤ, valid m v w ∧
      ∀ m' : ℝ, ∀ v' w' : ℤ, valid m' v' w' →
        ((v:ℝ)-w)^3/6 ≤ ((v':ℝ)-w')^3/6) ↔ m= -12 ∨ m=26 := by
  constructor
  · rintro ⟨v,w,hv,hmin⟩
    obtain ⟨hs,hp⟩ := sum_prod hv
    have hd : 5≤v-w := min_gap v w hv.1 hp
    have hwit : valid (-12) 12 7 := by norm_num [valid]
    have hsml := hmin (-12) 12 7 hwit
    norm_num at hsml
    have hdR : (5:ℝ)≤(v:ℝ)-w := by exact_mod_cast hd
    have hgapR : (v:ℝ)-w=5 := by
      by_contra hn
      have hgt : 5<(v:ℝ)-w := lt_of_le_of_ne hdR (Ne.symm hn)
      nlinarith [mul_pos (sub_pos.mpr hgt) (show 0<((v:ℝ)-w)^2+5*((v:ℝ)-w)+25 by nlinarith)]
    have hgap : v-w=5 := by exact_mod_cast hgapR
    have he : (v+w)^2=361 := by nlinarith
    have hfactor : (v+w-19)*(v+w+19)=0 := by nlinarith
    rcases mul_eq_zero.mp hfactor with h|h
    · left
      have hh : ((v:ℝ)+w)=19 := by exact_mod_cast (show v+w=19 by omega)
      linarith
    · right
      have hh : ((v:ℝ)+w)= -19 := by exact_mod_cast (show v+w= -19 by omega)
      linarith
  · rintro (rfl|rfl)
    · refine ⟨12,7,by norm_num [valid],?_⟩
      intro m' v' w' hv'
      obtain ⟨_,hp⟩ := sum_prod hv'
      have hd := min_gap v' w' hv'.1 hp
      have hdR : (5:ℝ)≤(v':ℝ)-w' := by exact_mod_cast hd
      norm_num
      nlinarith [mul_nonneg (show 0≤(v':ℝ)-w'-5 by linarith)
        (show 0≤((v':ℝ)-w')^2+5*((v':ℝ)-w')+25 by nlinarith)]
    · refine ⟨-7,-12,by norm_num [valid],?_⟩
      intro m' v' w' hv'
      obtain ⟨_,hp⟩ := sum_prod hv'
      have hd := min_gap v' w' hv'.1 hp
      have hdR : (5:ℝ)≤(v':ℝ)-w' := by exact_mod_cast hd
      norm_num
      nlinarith [mul_nonneg (show 0≤(v':ℝ)-w'-5 by linarith)
        (show 0≤((v':ℝ)-w')^2+5*((v':ℝ)-w')+25 by nlinarith)]
#print axioms sum_prod
#print axioms min_gap
#print axioms minimum_slopes
end LeanMathProofs.Range0701_0750.N0724
