import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic
/- Janous, MIA 4 (2001) Lemma §2 p370,
   https://files.ele-math.com/articles/mia-04-35.pdf#page=2.
   Threshold used for the sharp Heronian/power mean constants. -/
namespace LeanMathProofs.Range0901_0950.N0906
theorem solution (w:ℝ) (hw:0<w) :
    (w<2 → (4:ℝ)^(w+2)<(w+2)^4) ∧ (2<w → (w+2)^4<(4:ℝ)^(w+2)) := by
  have H:=strictConcaveOn_log_Ioi
  have h2:Real.log 2=Real.log 4/2:=by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; ring
  have hp:0<w+2:=by linarith
  have convertL : Real.log ((4:ℝ)^(w+2))=(w+2)*Real.log 4:=Real.log_rpow (by norm_num) _
  have convertR : Real.log ((w+2)^4)=4*Real.log (w+2):=by rw [Real.log_pow];norm_num
  constructor
  · intro hw'
    have A:=H.2 (show (2:ℝ)∈Set.Ioi 0 by norm_num) (show (4:ℝ)∈Set.Ioi 0 by norm_num) (by norm_num : (2:ℝ)≠4) (show 0<1-w/2 by linarith) (show 0<w/2 by linarith) (by ring :1-w/2+w/2=1)
    simp only [smul_eq_mul] at A
    rw [show (1-w/2)*2+(w/2)*4=w+2 by ring,h2] at A
    apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos (by norm_num) _) (pow_pos hp _)).mp
    rw [convertL,convertR]; nlinarith only [A]
  · intro hw'
    let t:ℝ:=2/w
    have ht:0<t:=div_pos (by norm_num) hw
    have ht':t<1:=(div_lt_one hw).mpr hw'
    have A:=H.2 (show (2:ℝ)∈Set.Ioi 0 by norm_num) (show w+2∈Set.Ioi 0 from hp) (show (2:ℝ)≠w+2 by linarith) (sub_pos.mpr ht') ht (by ring :1-t+t=1)
    simp only [smul_eq_mul] at A
    have E:(1-t)*2+t*(w+2)=4:=by dsimp [t];field_simp [hw.ne'];ring
    rw [E,h2] at A
    have B:=mul_lt_mul_of_pos_left A hw
    have C:w*((1-t)*(Real.log 4/2)+t*Real.log (w+2))=(w-2)*(Real.log 4/2)+2*Real.log (w+2):=by dsimp [t];field_simp [hw.ne'];ring
    rw [C] at B
    apply (Real.log_lt_log_iff (pow_pos hp _) (Real.rpow_pos_of_pos (by norm_num) _)).mp
    rw [convertL,convertR];nlinarith only [B]
#print axioms solution
end LeanMathProofs.Range0901_0950.N0906
