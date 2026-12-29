import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic
/- Matkovic and Pecaric, DOI10.7153/jmi-01-06, Thm2 Eq(7), p48. -/
namespace LeanMathProofs.Range0601_0650.N0606
open Finset
open scoped BigOperators
noncomputable def mean {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (p : ι→ℝ) (x : ι→E) : E := (∑ i,p i)⁻¹ • ∑ i,p i • x i
theorem solution {ι κ E : Type*} [Fintype ι] [Fintype κ] [AddCommGroup E] [Module ℝ E]
    {U : Set E} {f : E→ℝ} (hf : ConvexOn ℝ U f)
    (p : ι→ℝ) (w : κ→ℝ) (x : ι→E) (y : κ→E)
    (_hp : ∀ i,0≤p i) (hw : ∀ j,0≤w j) (_hx : ∀ i,x i∈U) (hy : ∀ j,y j∈U)
    (hW : 0<∑ j,w j) (hD : 0<(∑ i,p i)-(∑ j,w j))
    (hres : ((∑ i,p i)-(∑ j,w j))⁻¹ • ((∑ i,p i • x i)-(∑ j,w j • y j))∈U) :
    let P := ∑ i,p i
    let W := ∑ j,w j
    let z := (P-W)⁻¹ • ((∑ i,p i • x i)-(∑ j,w j • y j))
    f z≥(P*f (mean p x)-W*f (mean w y))/(P-W) ∧
    (P*f (mean p x)-W*f (mean w y))/(P-W)≥
      (P*f (mean p x)-∑ j,w j*f (y j))/(P-W) := by
  dsimp only
  let P := ∑ i,p i
  let W := ∑ j,w j
  let D := P-W
  let z := D⁻¹ • ((∑ i,p i • x i)-(∑ j,w j • y j))
  change 0<W at hW
  change 0<D at hD
  change z∈U at hres
  have hP : 0<P := by dsimp [D] at hD; linarith
  have hws : (∑ j,w j/W)=1 := by rw [←sum_div]; change W/W=1; exact div_self hW.ne'
  have wy : (∑ j,(w j/W) • y j)=mean w y := by
    unfold mean
    rw [Finset.smul_sum]
    apply sum_congr rfl
    intro j _
    rw [smul_smul]
    congr 1
    change w j/W=W⁻¹*w j
    ring
  have hymean := hf.1.sum_mem (t:=(univ : Finset κ)) (w:=fun j=>w j/W) (z:=y)
    (fun j _=>div_nonneg (hw j) hW.le) hws (fun j _=>hy j)
  rw [wy] at hymean
  have HJ := hf.map_sum_le (t:=(univ : Finset κ)) (w:=fun j=>w j/W) (p:=y)
    (fun j _=>div_nonneg (hw j) hW.le) hws (fun j _=>hy j)
  rw [wy] at HJ
  simp only [smul_eq_mul] at HJ
  have hfwy : (∑ j,w j/W*f (y j))=(∑ j,w j*f (y j))/W := by
    rw [Finset.sum_div]
    apply sum_congr rfl; intro j _; ring
  rw [hfwy] at HJ
  have HJ' := (le_div_iff₀ hW).mp HJ
  have Heq : (D/P) • z+(W/P) • mean w y=mean p x := by
    unfold z mean
    rw [smul_smul,smul_smul,smul_sub]
    change (D/P*D⁻¹) • (∑ i,p i • x i) -
      (D/P*D⁻¹) • (∑ j,w j • y j) + (W/P*W⁻¹) • (∑ j,w j • y j)=P⁻¹ • (∑ i,p i • x i)
    rw [show D/P*D⁻¹=P⁻¹ by field_simp [hD.ne',hP.ne']; ring,show W/P*W⁻¹=P⁻¹ by field_simp [hW.ne',hP.ne']; ring]
    abel
  have hwt : D/P+W/P=1 := by rw [←add_div,show D+W=P by dsimp [D];ring,div_self hP.ne']
  have H := hf.2 hres hymean (div_nonneg hD.le hP.le) (div_nonneg hW.le hP.le) hwt
  rw [Heq] at H
  simp only [smul_eq_mul] at H
  have H' := (le_div_iff₀ hP).mp (show f (mean p x)≤(D*f z+W*f (mean w y))/P by convert H using 1; ring)
  change (P*f (mean p x)-W*f (mean w y))/D≤f z ∧
    (P*f (mean p x)-∑ j,w j*f (y j))/D≤(P*f (mean p x)-W*f (mean w y))/D
  constructor
  · apply (div_le_iff₀ hD).mpr
    linarith
  · apply (div_le_div_iff_of_pos_right hD).mpr
    linarith
#print axioms solution
end LeanMathProofs.Range0601_0650.N0606
