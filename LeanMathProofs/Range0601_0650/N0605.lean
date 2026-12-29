import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic
/- Matkovic and Pecaric, DOI10.7153/jmi-01-06, Thm1 Eq(4), pp46–47.
   Convex-hull points encoded by their barycentric coefficients. -/
namespace LeanMathProofs.Range0601_0650.N0605
open Finset
open scoped BigOperators
theorem solution {ι κ E : Type*} [Fintype ι] [Fintype κ] [AddCommGroup E] [Module ℝ E]
    {U : Set E} {f : E→ℝ} (hf : ConvexOn ℝ U f)
    (p : ι→ℝ) (w : κ→ℝ) (x : ι→E) (l : κ→ι→ℝ)
    (hw : ∀ j,0≤w j) (hx : ∀ i,x i∈U)
    (hl : ∀ j i,0≤l j i) (hls : ∀ j,∑ i,l j i=1)
    (hp : ∀ i,∑ j,w j≤p i) (hD : 0<(∑ i,p i)-(∑ j,w j)) :
    let y (j : κ) := ∑ i,l j i • x i
    let D := (∑ i,p i)-(∑ j,w j)
    f (D⁻¹ • ((∑ i,p i • x i)-(∑ j,w j • y j)))≤
      ((∑ i,p i*f (x i))-(∑ j,w j*f (y j)))/D := by
  dsimp only
  let y (j : κ) := ∑ i,l j i • x i
  let D := (∑ i,p i)-(∑ j,w j)
  let r (i : ι) := p i-∑ j,w j*l j i
  change 0<D at hD
  have hr (i : ι) : 0≤r i := by
    unfold r
    apply sub_nonneg.mpr
    apply le_trans (sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (show l j i≤1 by
      rw [←hls j]; exact single_le_sum (fun k _=>hl j k) (mem_univ i)) (hw j))) _
    simpa using hp i
  have hrs : ∑ i,r i=D := by
    unfold r D
    rw [sum_sub_distrib,sum_comm]
    simp_rw [← mul_sum,hls,mul_one]
  have hn : ∑ i,r i/D=1 := by rw [←sum_div,hrs,div_self hD.ne']
  have HJ := hf.map_sum_le (t:=(univ : Finset ι)) (w:=fun i=>r i/D) (p:=x)
    (fun i _=>div_nonneg (hr i) hD.le) hn (fun i _=>hx i)
  have Heq : (∑ i,(r i/D) • x i)=D⁻¹ • ((∑ i,p i • x i)-(∑ j,w j • y j)) := by
    rw [smul_sub,smul_sum,smul_sum]
    have H (i : ι) : (r i/D) • x i = D⁻¹ • p i • x i-∑ j,D⁻¹ • (w j*l j i) • x i := by
      rw [←smul_sum,←sum_smul,←smul_sub,←sub_smul,smul_smul]
      congr 1
      dsimp [r]; ring
    simp_rw [H,sum_sub_distrib]
    congr 1
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    unfold y
    simp_rw [smul_sum,smul_smul]
  rw [Heq] at HJ
  simp only [smul_eq_mul] at HJ
  have Hright : (∑ i,r i/D*f (x i))=((∑ i,p i*f (x i))-(∑ j,w j*(∑ i,l j i*f (x i))))/D := by
    have H (i : ι) : r i/D*f (x i)=(p i*f (x i)-∑ j,w j*l j i*f (x i))/D := by
      dsimp [r]; rw [←sum_mul]; ring
    simp_rw [H,←sum_div,sum_sub_distrib]
    rw [sum_comm]
    congr 2
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [Hright] at HJ
  have hy (j : κ) : f (y j)≤∑ i,l j i*f (x i) := by
    simpa only [y,smul_eq_mul] using hf.map_sum_le (t:=(univ : Finset ι)) (w:=l j) (p:=x)
      (fun i _=>hl j i) (hls j) (fun i _=>hx i)
  have he := sum_le_sum (s:=(univ : Finset κ)) (fun j _=>mul_le_mul_of_nonneg_left (hy j) (hw j))
  exact HJ.trans (div_le_div_of_nonneg_right (sub_le_sub_left he _) hD.le)
#print axioms solution
end LeanMathProofs.Range0601_0650.N0605
