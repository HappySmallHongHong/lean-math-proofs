import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic
/- Tang–Ji–Wang MIA27 (2024), Lemma1 p352,
 DOI 10.7153/mia-2024-27-25. Generalized James comparison. Both the
 printed x-y at p348 and usual x-z versions of the James numerator
 are bounded, since z=y is admissible for a≥0. -/
namespace LeanMathProofs.Range1051_1100.N1083
open Real Set
variable {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
noncomputable def denom (p:ℝ) (x y z:X):ℝ := (2:ℝ)^(p-2)*‖x‖^p+(2:ℝ)^(p-3)*(‖y‖^p+‖z‖^p)
noncomputable def ratio (p:ℝ) (x y z:X):ℝ := min (‖x+y‖^p) (‖x-z‖^p)/denom p x y z
def values (a p:ℝ):Set ℝ := {r|∃ x y z:X, (x≠0∨y≠0∨z≠0)∧‖y-z‖≤a*‖x‖∧r=ratio p x y z}
def james (a:ℝ) : Set ℝ := {r|∃ x y z:X,‖x‖≤1∧‖y‖≤1∧‖z‖≤1∧‖y-z‖≤a*‖x‖∧r=min ‖x+y‖ ‖x-z‖}
def jamesPrinted (a:ℝ) : Set ℝ := {r|∃ x y z:X,‖x‖≤1∧‖y‖≤1∧‖z‖≤1∧‖y-z‖≤a*‖x‖∧r=min ‖x+y‖ ‖x-y‖}
omit [NormedSpace ℝ X] in
private theorem positive (p:ℝ) (_hp:1<p) (x y z:X) (h:x≠0∨y≠0∨z≠0):0<denom p x y z:=by
  unfold denom
  rcases h with h|h|h <;> have:=norm_pos_iff.mpr h <;> positivity
omit [NormedSpace ℝ X] in
private theorem denom_bound (p:ℝ) (hp:1<p) (x y z:X) (hx:‖x‖≤1) (hy:‖y‖≤1) (hz:‖z‖≤1):
    denom p x y z≤(2:ℝ)^(p-1):=by
  have hx':‖x‖^p≤1:=by simpa using rpow_le_rpow (norm_nonneg x) hx (by linarith:0≤p)
  have hy':‖y‖^p≤1:=by simpa using rpow_le_rpow (norm_nonneg y) hy (by linarith:0≤p)
  have hz':‖z‖^p≤1:=by simpa using rpow_le_rpow (norm_nonneg z) hz (by linarith:0≤p)
  unfold denom
  have H1:=mul_le_mul_of_nonneg_left hx' (rpow_nonneg (by norm_num:0≤(2:ℝ)) (p-2))
  have H2:=mul_le_mul_of_nonneg_left (add_le_add hy' hz') (rpow_nonneg (by norm_num:0≤(2:ℝ)) (p-3))
  have E:(2:ℝ)^(p-1)=2*(2:ℝ)^(p-2):=calc
    _=(2:ℝ)^(1+(p-2)):=by congr 1;ring
    _=_:=by rw [rpow_add (by norm_num:0<(2:ℝ)),rpow_one]
  have F:(2:ℝ)^(p-2)=2*(2:ℝ)^(p-3):=calc
    _=(2:ℝ)^(1+(p-3)):=by congr 1;ring
    _=_:=by rw [rpow_add (by norm_num:0<(2:ℝ)),rpow_one]
  nlinarith only [H1,H2,E,F]
omit [NormedSpace ℝ X] in
theorem solution (p a C J Jp:ℝ) (hp:1<p) (ha:0≤a)
    (hunit:∃ x:X,‖x‖=1) (hC:IsLUB (values (X:=X) a p) C)
    (hJ:IsLUB (james (X:=X) a) J) (hJp:IsLUB (jamesPrinted (X:=X) a) Jp) :
    J≤(2:ℝ)^((p-1)/p)*C^(1/p) ∧ Jp≤(2:ℝ)^((p-1)/p)*C^(1/p):=by
  obtain ⟨u,hu⟩:=hunit
  have un:u≠0:=by intro h;subst u;simp at hu
  have hc:0≤C:=(show 0≤ratio p u 0 0 by unfold ratio; exact div_nonneg (le_min (rpow_nonneg (norm_nonneg _) _) (rpow_nonneg (norm_nonneg _) _)) (positive p hp u 0 0 (Or.inl un)).le).trans
    (hC.1 ⟨u,0,0,Or.inl un,by simpa using mul_nonneg ha (norm_nonneg u),rfl⟩)
  have P (x y z:X) (hx:‖x‖≤1) (hy:‖y‖≤1) (hz:‖z‖≤1) (h:‖y-z‖≤a*‖x‖):
      min ‖x+y‖ ‖x-z‖≤(2:ℝ)^((p-1)/p)*C^(1/p):=by
    by_cases hh:x≠0∨y≠0∨z≠0
    · have hB:=hC.1 ⟨x,y,z,hh,h,rfl⟩
      unfold ratio at hB
      have H: min (‖x+y‖^p) (‖x-z‖^p) ≤ C*denom p x y z:=(div_le_iff₀ (positive p hp x y z hh)).mp hB
      have H':(min ‖x+y‖ ‖x-z‖)^p≤C*(2:ℝ)^(p-1):=by
        have E:(min ‖x+y‖ ‖x-z‖)^p=min (‖x+y‖^p) (‖x-z‖^p):=by
          rcases le_total ‖x+y‖ ‖x-z‖ with h|h
          · rw [min_eq_left h,min_eq_left (rpow_le_rpow (norm_nonneg _) h (by linarith))]
          · rw [min_eq_right h,min_eq_right (rpow_le_rpow (norm_nonneg _) h (by linarith))]
        rw [←E] at H
        exact H.trans (mul_le_mul_of_nonneg_left (denom_bound p hp x y z hx hy hz) hc)
      have n:0≤min ‖x+y‖ ‖x-z‖:=le_min (norm_nonneg _) (norm_nonneg _)
      have H'':=rpow_le_rpow (rpow_nonneg n _) H' (by positivity:0≤1/p)
      rw [←rpow_mul n,show p*(1/p)=1 by field_simp,rpow_one,mul_rpow hc (by positivity),←rpow_mul (by norm_num:0≤(2:ℝ))] at H''
      simpa [div_eq_mul_inv,mul_comm] using H''
    · push_neg at hh
      obtain ⟨rfl,rfl,rfl⟩:=hh
      simp
      positivity
  constructor
  · apply hJ.2
    rintro r ⟨x,y,z,hx,hy,hz,h,rfl⟩
    exact P x y z hx hy hz h
  · apply hJp.2
    rintro r ⟨x,y,z,hx,hy,hz,h,rfl⟩
    exact P x y y hx hy hy (by simpa using mul_nonneg ha (norm_nonneg x))
#print axioms solution
end LeanMathProofs.Range1051_1100.N1083
