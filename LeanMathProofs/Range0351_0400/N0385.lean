import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/- DOI 10.7153/jmi-2026-20-47, Proposition 1, p.787. -/
namespace LeanMathProofs.Range0351_0400.N0385
open Real Set
theorem solution {t v : ℝ} (ht : 0<t) (hv : 0≤v) (hv1 : v≤1) :
    (1+v*(1-v)*(t-1)^2/t)^(min (1-v) v) ≤ ((1-v)+v*t)/t^v := by
  let A := (1-v)+v*t
  let B := (1-v)*t+v
  have hA : 0 < A := by
    dsimp [A]
    by_cases H : v=0
    · simp [H]
    · exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos (lt_of_le_of_ne hv (Ne.symm H)) ht)
  have hB : 0 < B := by
    dsimp [B]
    by_cases H : v=1
    · simp [H]
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne hv1 H)) ht) hv
  have hprod : 1+v*(1-v)*(t-1)^2/t = A*B/t := by
    dsimp [A,B]
    field_simp
    ring
  rw [hprod]
  apply (strictMonoOn_log.le_iff_le (show (A*B/t)^(min (1-v) v) ∈ Ioi 0 from rpow_pos_of_pos (by positivity) _)
    (show (A/t^v) ∈ Ioi 0 from div_pos hA (rpow_pos_of_pos ht _))).mp
  rw [log_rpow (by positivity), log_div (mul_ne_zero hA.ne' hB.ne') ht.ne',
    log_mul hA.ne' hB.ne', log_div hA.ne' (rpow_pos_of_pos ht v).ne', log_rpow ht]
  by_cases H : v ≤ 1-v
  · rw [min_eq_right H]
    have hd : 0<1-v := by linarith
    let r := v/(1-v)
    have hr0 : 0≤r := div_nonneg hv hd.le
    have hr1 : r≤1 := (div_le_iff₀ hd).2 (by simpa using H)
    have h := strictConcaveOn_log_Ioi.concaveOn.2 (show B∈Ioi 0 from hB)
      (show (1:ℝ)∈Ioi 0 by norm_num) hr0 (sub_nonneg.mpr hr1) (by ring : r+(1-r)=1)
    simp only [smul_eq_mul, mul_one, log_one, mul_zero, add_zero] at h
    have harg : r*B+(1-r)=A := by dsimp [r,A,B]; field_simp; ring
    rw [harg] at h
    have h' := mul_le_mul_of_nonneg_right h hd.le
    have hr : r*(1-v)=v := by dsimp [r]; field_simp
    nlinarith [show (r*log B)*(1-v)=v*log B by rw [mul_comm r (log B), mul_assoc,hr]; ring]
  · rw [min_eq_left (le_of_not_ge H)]
    have hd : 0<v := by linarith
    let r := (1-v)/v
    have hr0 : 0≤r := div_nonneg (by linarith) hd.le
    have hr1 : r≤1 := (div_le_iff₀ hd).2 (by linarith)
    have h := strictConcaveOn_log_Ioi.concaveOn.2 (show B∈Ioi 0 from hB)
      (show t∈Ioi 0 from ht) hr0 (sub_nonneg.mpr hr1) (by ring : r+(1-r)=1)
    simp only [smul_eq_mul] at h
    have harg : r*B+(1-r)*t=A := by dsimp [r,A,B]; field_simp; ring
    rw [harg] at h
    have h' := mul_le_mul_of_nonneg_right h hd.le
    have hr : r*v=1-v := by dsimp [r]; field_simp
    have hr' : (1-r)*v=2*v-1 := by nlinarith
    have hl : (r*log B+(1-r)*log t)*v=(1-v)*log B+(2*v-1)*log t := by
      calc
        _ = (r*v)*log B+((1-r)*v)*log t := by ring
        _ = _ := by rw [hr,hr']
    rw [hl] at h'
    linarith
#print axioms solution
end LeanMathProofs.Range0351_0400.N0385
