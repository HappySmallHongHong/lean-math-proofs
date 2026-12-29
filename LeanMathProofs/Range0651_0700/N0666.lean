import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic
/- Z. Li, T. Zhang, C.-J. Li, DOI10.7153/jmi-2020-14-40,
   Prop2 Eqs(4),(5), pp633–634. -/
namespace LeanMathProofs.Range0651_0700.N0666
open Real Set
private theorem convex_abs_rpow (p : ℝ) (hp : 1≤p) : ConvexOn ℝ univ (fun x : ℝ=>|x|^p) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  have H := (convexOn_rpow hp).2 (show |x|∈Ici (0:ℝ) from mem_Ici.mpr (abs_nonneg x)) (show |y|∈Ici (0:ℝ) from mem_Ici.mpr (abs_nonneg y)) ha hb hab
  simp only [smul_eq_mul] at H
  have he : |a*x+b*y|≤a*|x|+b*|y| := by simpa [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*x) (b*y)
  exact (rpow_le_rpow (abs_nonneg _) he (by linarith)).trans H
private theorem four {f : ℝ→ℝ} (hf : ConvexOn ℝ univ f)
    {a b c d : ℝ} (hab : a≤b) (hac : a≤c) (hbd : b≤d) (hcd : c≤d) (h : a+d=b+c) :
    f b+f c≤f a+f d := by
  by_cases hed : a=d
  · have hb : b=a := by linarith
    have hc : c=a := by linarith
    simp [hed.symm,hb,hc]
  have hD : 0<d-a := sub_pos.mpr (lt_of_le_of_ne (hab.trans hbd) hed)
  let t := (b-a)/(d-a)
  have ht : 0≤t := div_nonneg (sub_nonneg.mpr hab) hD.le
  have ht1 : t≤1 := (div_le_iff₀ hD).mpr (by linarith)
  have H1 := hf.2 (mem_univ a) (mem_univ d) (sub_nonneg.mpr ht1) ht (by ring : 1-t+t=1)
  have H2 := hf.2 (mem_univ d) (mem_univ a) (sub_nonneg.mpr ht1) ht (by ring : 1-t+t=1)
  simp only [smul_eq_mul] at H1 H2
  have h1 : (1-t)*a+t*d=b := by dsimp [t]; field_simp [hD.ne']; ring
  have h2 : (1-t)*d+t*a=c := by nlinarith
  rw [h1] at H1; rw [h2] at H2
  linarith
theorem solution (p x y z : ℝ) (hp : 1≤p) :
    (y*z≤0→|x+y+z|^p+|x|^p≤|x+y|^p+|x+z|^p) ∧
    (0≤y*z→|x+y|^p+|x+z|^p≤|x+y+z|^p+|x|^p) := by
  have H := convex_abs_rpow p hp
  constructor
  · intro hyz
    by_cases hy : 0≤y
    · by_cases hz : z≤0
      · simpa [add_comm,add_left_comm,add_assoc] using four H (a:=x+z) (b:=x+y+z) (c:=x) (d:=x+y) (by linarith) (by linarith) (by linarith) (by linarith) (by ring)
      · have hy0 : y=0 := by by_contra hh; have H := mul_pos (lt_of_le_of_ne hy (Ne.symm hh)) (show 0<z by linarith); linarith
        simp [hy0,add_comm]
    · have hy' : y<0 := by linarith
      have hz : 0≤z := nonneg_of_mul_nonpos_right hyz hy'
      simpa [add_comm,add_left_comm,add_assoc] using four H (a:=x+y) (b:=x+y+z) (c:=x) (d:=x+z) (by linarith) (by linarith) (by linarith) (by linarith) (by ring)
  · intro hyz
    by_cases hy : 0≤y
    · by_cases hz : 0≤z
      · simpa [add_comm] using four H (a:=x) (b:=x+y) (c:=x+z) (d:=x+y+z) (by linarith) (by linarith) (by linarith) (by linarith) (by ring)
      · have hy0 : y=0 := by
          by_contra hh
          have hh' := mul_neg_of_pos_of_neg (lt_of_le_of_ne hy (Ne.symm hh)) (show z<0 by linarith)
          linarith
        simp [hy0,add_comm]
    · have hy' : y<0 := by linarith
      have hz : z≤0 := nonpos_of_mul_nonneg_right hyz hy'
      simpa [add_comm] using four H (a:=x+y+z) (b:=x+y) (c:=x+z) (d:=x) (by linarith) (by linarith) (by linarith) (by linarith) (by ring)
#print axioms solution
end LeanMathProofs.Range0651_0700.N0666
