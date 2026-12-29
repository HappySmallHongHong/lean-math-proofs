import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Euclid 2026, Q8(a): a tangent and two diameters

Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2026EuclidContest.html

We express all point coordinates relative to O, so translation is already
eliminated and no rotation or orientation is assumed. A=(ax,ay), B=-A,
U=(ux,uy), V=-U, C=(cx,cy). The two radius equations describe both
diameters. The tangent condition uses perpendicularity to OA. The
intersection on segment BC is encoded by an affine parameter t in [0,1],
and the equation of squared distances is exactly BU=2 UC. This proof
derives the internal-division parameter rather than assuming it.
-/
namespace LeanMathProofs.Range0001_0050.N0016

def normSq (x y : ℝ) : ℝ := x^2 + y^2
def dot (x y a b : ℝ) : ℝ := x*a + y*b
def det (x y a b : ℝ) : ℝ := x*b - y*a
noncomputable def triArea (ax ay bx bY cx cy : ℝ) : ℝ :=
  |det (bx-ax) (bY-ay) (cx-ax) (cy-ay)| / 2

theorem tangent_circle_area
    (ax ay cx cy ux uy t : ℝ)
    (hA : normSq ax ay = 4)
    (hU : normSq ux uy = 4)
    (hC : 4 < normSq cx cy)
    (hT : dot ax ay (cx - ax) (cy - ay) = 0)
    (_ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hux : ux = (1-t)*(-ax) + t*cx)
    (huy : uy = (1-t)*(-ay) + t*cy)
    (hRatio : normSq (ux+ax) (uy+ay) = 4 * normSq (cx-ux) (cy-uy)) :
    triArea cx cy ux uy (-ux) (-uy) = 4 * Real.sqrt 2 / 3 := by
  have hDot : dot ax ay cx cy = 4 := by
    unfold dot at hT ⊢
    unfold normSq at hA
    nlinarith [hT, hA]
  let D : ℝ := normSq (cx+ax) (cy+ay)
  have hDexpr : D = normSq cx cy + 2 * dot ax ay cx cy + normSq ax ay := by
    dsimp [D, normSq, dot]
    ring
  have hDpos : 0 < D := by linarith [hDexpr, hDot, hA, hC]
  have hBU : normSq (ux+ax) (uy+ay) = t^2 * D := by
    rw [hux, huy]
    dsimp [D, normSq]
    ring
  have hUC : normSq (cx-ux) (cy-uy) = (1-t)^2 * D := by
    rw [hux, huy]
    dsimp [D, normSq]
    ring
  have hfactor : (t^2 - 4*(1-t)^2) * D = 0 := by
    rw [hBU, hUC] at hRatio
    linear_combination hRatio
  have hzero := (mul_eq_zero.mp hfactor).resolve_right (ne_of_gt hDpos)
  have htFactor : (3*t-2)*(2-t) = 0 := by linear_combination hzero
  have htVal : t = 2/3 := by
    have hneq : 2-t ≠ 0 := by linarith
    have eq0 := (mul_eq_zero.mp htFactor).resolve_right hneq
    linarith
  have hUexpr : 9 * normSq ux uy =
      normSq ax ay - 4 * dot ax ay cx cy + 4 * normSq cx cy := by
    rw [hux, huy, htVal]
    unfold normSq dot
    ring
  have hCnorm : normSq cx cy = 12 := by linarith [hUexpr, hU, hA, hDot]
  have hdetSq : (det ax ay cx cy)^2 =
      normSq ax ay * normSq cx cy - (dot ax ay cx cy)^2 := by
    unfold normSq dot det
    ring
  rw [hA, hCnorm, hDot] at hdetSq
  norm_num at hdetSq
  have hAbsSq : |det ax ay cx cy|^2 = (32 : ℝ) := by
    by_cases hnon : 0 ≤ det ax ay cx cy
    · simpa only [abs_of_nonneg hnon] using hdetSq
    · rw [abs_of_neg (lt_of_not_ge hnon)]
      nlinarith
  have hsqrt : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have habsFactor : (|det ax ay cx cy| - 4*Real.sqrt 2) *
      (|det ax ay cx cy| + 4*Real.sqrt 2) = 0 := by nlinarith [hAbsSq, hsqrt]
  have habsVal : |det ax ay cx cy| = 4*Real.sqrt 2 := by
    have hne : |det ax ay cx cy| + 4*Real.sqrt 2 ≠ 0 :=
      ne_of_gt (by linarith [abs_nonneg (det ax ay cx cy)])
    have heq := (mul_eq_zero.mp habsFactor).resolve_right hne
    linarith
  have hAreaDet : det (ux-cx) (uy-cy) (-ux-cx) (-uy-cy) =
      (2/3) * det ax ay cx cy := by
    rw [hux, huy, htVal]
    unfold det
    ring
  unfold triArea
  rw [hAreaDet, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3), habsVal]
  ring

-- A concrete configuration, demonstrating that the hypotheses are realizable.
theorem tangent_config_exists :
    ∃ ax ay cx cy ux uy t : ℝ,
      normSq ax ay = 4 ∧ normSq ux uy = 4 ∧ 4 < normSq cx cy ∧
      dot ax ay (cx-ax) (cy-ay) = 0 ∧ 0 ≤ t ∧ t ≤ 1 ∧
      ux = (1-t)*(-ax) + t*cx ∧ uy = (1-t)*(-ay) + t*cy ∧
      normSq (ux+ax) (uy+ay) = 4 * normSq (cx-ux) (cy-uy) := by
  have hq : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  refine ⟨-2, 0, -2, 2*Real.sqrt 2, -2/3, 4*Real.sqrt 2/3, 2/3, ?_⟩
  unfold normSq dot
  constructor
  · norm_num
  constructor
  · nlinarith [hq]
  constructor
  · nlinarith [hq]
  constructor
  · ring
  constructor
  · norm_num
  constructor
  · norm_num
  constructor
  · norm_num
  constructor
  · ring
  · ring

#print axioms tangent_circle_area
#print axioms tangent_config_exists
end LeanMathProofs.Range0001_0050.N0016
