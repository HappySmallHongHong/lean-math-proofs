import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0751_0800.N0762
noncomputable def lg (x : ℝ) := Real.log x/Real.log 10
noncomputable def F (x : ℝ) := x+lg x
lemma F_strict (a b : ℝ) (ha : 0<a) (hab : a<b) : F a<F b := by
  have hL : 0<Real.log (10:ℝ) := Real.log_pos (by norm_num)
  have hlog := Real.log_lt_log ha hab
  have hdiv : lg a<lg b := (div_lt_div_iff_of_pos_right hL).mpr hlog
  unfold F
  linarith
theorem solution (x y z : ℝ) (hx : 0<x) (hy : 0<y-1) (hz : 0<z-2) :
    (x+lg x=y-1 ∧ y+lg (y-1)=z-1 ∧ z+lg (z-2)=x+2) ↔
    x=1 ∧ y=2 ∧ z=3 := by
  constructor
  · rintro ⟨h1,h2,h3⟩
    let a := x
    let b := y-1
    let c := z-2
    have hab : F a=b := h1
    have hbc : F b=c := by unfold F; dsimp [b,c]; linarith
    have hca : F c=a := by unfold F; dsimp [a,c]; linarith
    have hae : a=b := by
      rcases lt_trichotomy a b with h|h|h
      · have hh := F_strict a b hx h
        rw [hab,hbc] at hh
        have hh' := F_strict b c hy hh
        rw [hbc,hca] at hh'
        linarith
      · exact h
      · have hh := F_strict b a hy h
        rw [hbc,hab] at hh
        have hh' := F_strict c b hz hh
        rw [hca,hbc] at hh'
        linarith
    have hbe : b=c := by rw [←hae,hab] at hbc; exact hbc
    have hlg : lg x=0 := by dsimp [a,b] at hae; linarith
    have hlog : Real.log x=0 := (div_eq_zero_iff.mp hlg).resolve_right (Real.log_pos (by norm_num)).ne'
    have hxe : x=1 := by
      have hh := congrArg Real.exp hlog
      simpa [Real.exp_log hx] using hh
    dsimp [a,b,c] at hae hbe
    exact ⟨hxe,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num [lg]
#print axioms solution
end LeanMathProofs.Range0751_0800.N0762
