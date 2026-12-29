import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic
/- Gao–Hou, OAM 19 (2025), Theorem 2.9, pp.35–36, DOI 10.7153/oam-2025-19-03. -/
namespace LeanMathProofs.Range1151_1200.N1194
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
def phaseSet (s t : ℝ) (x y : E) : Set ℝ :=
  {r | ∃ z : ℂ, ‖z‖ = 1 ∧ r = ‖((s : ℂ)*z) • x + ((t : ℂ)*conj z) • y‖}
noncomputable def radius (s t : ℝ) (x y : E) := sSup (phaseSet s t x y)
private theorem upper (s t : ℝ) (x y : E) :
  BddAbove (phaseSet s t x y) := by
  refine ⟨|s| *‖x‖+|t| *‖y‖, ?_⟩
  rintro r ⟨z,hz,rfl⟩
  calc
    _ ≤ _ := norm_add_le _ _
    _ = _ := by simp [norm_smul, norm_mul, hz, Complex.norm_conj]
private theorem nonempty (s t : ℝ) (x y : E) : (phaseSet s t x y).Nonempty :=
  ⟨_, 1, by simp, rfl⟩
private theorem le_rad (s t : ℝ) (x y : E) {z : ℂ} (hz : ‖z‖=1) :
    ‖((s:ℂ)*z) • x + ((t:ℂ)*conj z) • y‖ ≤ radius s t x y :=
  le_csSup (upper s t x y) ⟨z,hz,rfl⟩
theorem bounds (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : E) :
    max (s*‖x‖) (t*‖y‖) ≤ radius s t x y ∧
    radius s t x y ≤ (s+t)*max ‖x‖ ‖y‖ := by
  have h1 := le_rad s t x y (z:=1) (by simp)
  have h2 := le_rad s t x y (z:=Complex.I) (by simp)
  let u := (s:ℂ) • x
  let v := (t:ℂ) • y
  have ha : ‖u+v‖ ≤ radius s t x y := by simpa [u,v] using h1
  have hb : ‖u-v‖ ≤ radius s t x y := by
    have he : ((s:ℂ)*Complex.I) • x + ((t:ℂ)*conj Complex.I) • y = Complex.I • (u-v) := by
      simp only [u,v,Complex.conj_I,smul_sub,smul_smul]
      rw [mul_comm (s:ℂ) Complex.I, mul_neg, neg_smul, mul_comm (t:ℂ) Complex.I, sub_eq_add_neg]
    rw [he,norm_smul,Complex.norm_I,one_mul] at h2
    exact h2
  have hu : ‖u‖ ≤ radius s t x y := by
    have h := norm_add_le (u+v) (u-v)
    rw [show u+v+(u-v)=(2:ℂ) • u by module, norm_smul] at h
    norm_num at h
    linarith
  have hv : ‖v‖ ≤ radius s t x y := by
    have h := norm_sub_le (u+v) (u-v)
    rw [show u+v-(u-v)=(2:ℂ) • v by module,norm_smul] at h
    norm_num at h
    linarith
  have hue : ‖u‖ = s*‖x‖ := by simp [u,norm_smul,abs_of_nonneg hs]
  have hve : ‖v‖ = t*‖y‖ := by simp [v,norm_smul,abs_of_nonneg ht]
  refine ⟨max_le (hue ▸ hu) (hve ▸ hv), ?_⟩
  apply csSup_le (nonempty s t x y)
  rintro r ⟨z,hz,rfl⟩
  calc
    _ ≤ ‖((s:ℂ)*z) • x‖ + ‖((t:ℂ)*conj z) • y‖ := norm_add_le _ _
    _ = s*‖x‖+t*‖y‖ := by simp [norm_smul,norm_mul,hz,Complex.norm_conj,abs_of_nonneg hs,abs_of_nonneg ht]
    _ ≤ (s+t)*max ‖x‖ ‖y‖ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) hs) (mul_le_mul_of_nonneg_left (le_max_right ..) ht)
theorem subadd (s t : ℝ) (x y u v : E) :
    radius s t (x+u) (y+v) ≤ radius s t x y + radius s t u v := by
  apply csSup_le (nonempty ..)
  rintro r ⟨z,hz,rfl⟩
  rw [show ((s:ℂ)*z) • (x+u)+((t:ℂ)*conj z) • (y+v) =
    (((s:ℂ)*z) • x+((t:ℂ)*conj z) • y)+(((s:ℂ)*z) • u+((t:ℂ)*conj z) • v) by module]
  exact (norm_add_le _ _).trans (add_le_add (le_rad s t x y hz) (le_rad s t u v hz))
theorem homog (s t : ℝ) (a : ℂ) (x y : E) :
    radius s t (a • x) (conj a • y) = ‖a‖ * radius s t x y := by
  by_cases ha : a = 0
  · subst a
    simp only [map_zero,zero_smul,norm_zero,zero_mul]
    apply le_antisymm
    · apply csSup_le (nonempty ..)
      rintro r ⟨z,hz,rfl⟩
      simp
    · simpa using le_rad s t (0:E) 0 (z:=1) (by simp)
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let c : ℂ := a / (‖a‖ : ℂ)
  have hc : ‖c‖ = 1 := by simp [c,norm_div,abs_of_nonneg (norm_nonneg a), ne_of_gt hna]
  have he : (‖a‖:ℂ) * c = a := by
    dsimp [c]
    field_simp [ne_of_gt hna]
  have hce : (‖a‖:ℂ) * conj c = conj a := by
    convert congrArg conj he using 1; simp
  have calcPhase (z : ℂ) :
      ‖((s:ℂ)*z) • (a • x) + ((t:ℂ)*conj z) • (conj a • y)‖ =
        ‖a‖ * ‖((s:ℂ)*(z*c)) • x+((t:ℂ)*conj (z*c)) • y‖ := by
    have h : ((s:ℂ)*z) • (a • x) + ((t:ℂ)*conj z) • (conj a • y) =
        (‖a‖:ℂ) • (((s:ℂ)*(z*c)) • x+((t:ℂ)*conj (z*c)) • y) := by
      calc
        _ = ((s:ℂ)*z) • (((‖a‖:ℂ)*c) • x) + ((t:ℂ)*conj z) • (((‖a‖:ℂ)*conj c) • y) := by rw [he,hce]
        _ = _ := by simp only [smul_add,smul_smul,map_mul]; congr 1 <;> congr 1 <;> ring
    rw [h,norm_smul]
    simp [abs_of_nonneg (norm_nonneg a)]
  apply le_antisymm
  · apply csSup_le (nonempty ..)
    rintro r ⟨z,hz,rfl⟩
    rw [calcPhase]
    exact mul_le_mul_of_nonneg_left (le_rad s t x y (z:=z*c) (by simp [norm_mul,hz,hc])) hna.le
  · rw [mul_comm, ← le_div_iff₀ hna]
    apply csSup_le (nonempty ..)
    rintro r ⟨z,hz,rfl⟩
    have hzn : ‖z/c‖=1 := by simp [norm_div,hz,hc]
    have h := le_rad s t (a • x) (conj a • y) hzn
    rw [calcPhase,div_mul_cancel₀ _ (norm_ne_zero_iff.mp (by rw [hc]; norm_num))] at h
    exact (le_div_iff₀ hna).mpr (by simpa [mul_comm] using h)
theorem norm_properties (S : E → E) (hzero : S 0 = 0)
    (hadd : ∀ x y, S (x+y) = S x+S y)
    (hsmul : ∀ (a : ℂ) x, S (a • x) = conj a • S x)
    (hinv : ∀ x, S (S x)=x) (s t : ℝ) (hs : 0≤s) (ht : 0≤t) (hst : 0<s+t) :
    (∀ x, 0≤radius s t x (S x)) ∧
    (∀ x, radius s t x (S x)=0 ↔ x=0) ∧
    (∀ x y, radius s t (x+y) (S (x+y)) ≤ radius s t x (S x)+radius s t y (S y)) ∧
    (∀ (a : ℂ) x, radius s t (a • x) (S (a • x))=‖a‖*radius s t x (S x)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    exact (norm_nonneg _).trans (le_rad s t x (S x) (z:=1) (by simp))
  · intro x
    constructor
    · intro he
      have h := (bounds s t hs ht x (S x)).1
      rw [he,max_le_iff] at h
      rcases lt_or_eq_of_le hs with hp|hz
      · exact norm_eq_zero.mp (le_antisymm ((nonpos_of_mul_nonpos_right h.1 hp)) (norm_nonneg _))
      · have hp : 0<t := by linarith
        have hS := norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h.2 hp) (norm_nonneg _))
        rw [← hinv x,hS,hzero]
    · rintro rfl
      rw [hzero]
      apply le_antisymm
      · apply csSup_le (nonempty ..)
        rintro r ⟨z,hz,rfl⟩
        simp
      · simpa using le_rad s t (0:E) 0 (z:=1) (by simp)
  · intro x y
    rw [hadd]
    exact subadd s t x (S x) y (S y)
  · intro a x
    rw [hsmul]
    exact homog s t a x (S x)
end LeanMathProofs.Range1151_1200.N1194
#print axioms LeanMathProofs.Range1151_1200.N1194.bounds
#print axioms LeanMathProofs.Range1151_1200.N1194.subadd
#print axioms LeanMathProofs.Range1151_1200.N1194.homog
#print axioms LeanMathProofs.Range1151_1200.N1194.norm_properties
