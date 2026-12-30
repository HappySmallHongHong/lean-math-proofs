import Mathlib

/- AkimaDistalSecantInfluence — SciPy Akima1DInterpolator Notes d_i and weights Akima vs makima
Four adjacent unit-grid secants, Akima distal perturbation strictly changes derivative while PCHIP uses local secants; actual ordinary and modified Akima derivative values.
https://docs.scipy.org/doc/scipy/reference/generated/scipy.interpolate.Akima1DInterpolator.html -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1851_1900.N1870
def akima (a b c d : ℝ) := (|d-c| *b+|b-a| *c)/(|d-c| +|b-a|)
def makima (a b c d : ℝ) :=
 ((|d-c| +|d+c|/2)*b+(|b-a| +|b+a|/2)*c)/(|d-c| +|d+c|/2+(|b-a| +|b+a|/2))
theorem distal_strict (a b c d e : ℝ) (hab : a < b) (hbc : b < c) (hcd : c ≤ d) (hde : d < e) :
 akima a b c e < akima a b c d := by
 have hce : c ≤ e := le_trans hcd hde.le
 unfold akima
 simp only [abs_of_nonneg (sub_nonneg.mpr hab.le),abs_of_nonneg (sub_nonneg.mpr hcd),abs_of_nonneg (sub_nonneg.mpr hce)]
 have hd : 0 < d-c+(b-a) := by linarith
 have he : 0 < e-c+(b-a) := by linarith
 rw [div_lt_div_iff₀ he hd]
 have hh := mul_pos (sub_pos.mpr hbc) (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hde))
 nlinarith only [hh]
def secant (y : Fin 5 → ℝ) (i : Fin 4) : ℝ := y ⟨i.val+1,by omega⟩-y ⟨i.val,by omega⟩
def sample (d : ℝ) (i : Fin 5) : ℝ := if i.val < 2 then 0 else if i.val=2 then 1 else if i.val=3 then 3 else 3+d
theorem actual_secants (d : ℝ) :
 secant (sample d) 0=0 ∧ secant (sample d) 1=1 ∧ secant (sample d) 2=2 ∧ secant (sample d) 3=d := by
 refine ⟨?_,?_,?_,?_⟩
 · change (0:ℝ)-0=0; ring
 · change (1:ℝ)-0=1; ring
 · change (3:ℝ)-1=2; ring
 · change 3+d-3=d; ring
theorem actual_distal : akima 0 1 2 2=2 ∧ akima 0 1 2 3=3/2 ∧
 makima 0 1 2 2=10/7 ∧ makima 0 1 2 3=13/10 ∧ (2*1*2:ℝ)/(1+2)=4/3 := by
 norm_num [akima,makima]
#print axioms distal_strict
#print axioms actual_secants
#print axioms actual_distal
end LeanMathProofs.Range1851_1900.N1870
