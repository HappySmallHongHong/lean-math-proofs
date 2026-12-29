import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic
/- L. Horváth, JMI18 (2024), Proposition 6(a,b) p.310,
   https://files.ele-math.com/articles/jmi-18-17.pdf#page=24.
   Perspective of a coordinate-convex generator and divergence swap. -/
namespace LeanMathProofs.Range0801_0850.N0847
open Set Finset
open scoped BigOperators
def CC (f:ℝ→ℝ→ℝ) := (∀ u>0,ConvexOn ℝ (Set.Ioi 0) (fun t=>f t u)) ∧
  (∀ u>0,ConvexOn ℝ (Set.Ioi 0) (f u))
noncomputable def perspective (f:ℝ→ℝ→ℝ) (s t:ℝ):ℝ := s*t*f s⁻¹ t⁻¹
noncomputable def divergence {ι κ:Type*} [Fintype ι] [Fintype κ]
    (f:ℝ→ℝ→ℝ) (p q:ι→ℝ) (r s:κ→ℝ):ℝ :=
  ∑ i,∑ j,q i*s j*f (p i/q i) (r j/s j)
private theorem one_persp (g:ℝ→ℝ) (hg:ConvexOn ℝ (Set.Ioi 0) g) :
    ConvexOn ℝ (Set.Ioi 0) (fun t=>t*g t⁻¹) := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ha hb hab
  have hx':0<x := hx
  have hy':0<y := hy
  let z:=a*x+b*y
  have hz:0<z := by
    by_contra! H
    have h1:0≤a*x := by positivity
    have h2:0≤b*y := by positivity
    dsimp [z] at H
    have e1:a*x=0 := by linarith
    have e2:b*y=0 := by linarith
    rcases mul_eq_zero.mp e1 with h|h <;> rcases mul_eq_zero.mp e2 with h'|h' <;> linarith
  let A:=a*x/z
  let B:=b*y/z
  have HA:0≤A := by positivity
  have HB:0≤B := by positivity
  have HS:A+B=1 := by dsimp [A,B];rw [←add_div];change z/z=1; exact div_self hz.ne'
  have H:=hg.2 (show x⁻¹∈Set.Ioi 0 from inv_pos.mpr hx') (show y⁻¹∈Set.Ioi 0 from inv_pos.mpr hy') HA HB HS
  simp only [smul_eq_mul] at H ⊢
  have E:A*x⁻¹+B*y⁻¹=z⁻¹ := by
    have EA:A*x⁻¹=a/z := by dsimp [A];field_simp [hx'.ne',hz.ne'];ring
    have EB:B*y⁻¹=b/z := by dsimp [B];field_simp [hy'.ne',hz.ne'];ring
    rw [EA,EB,←add_div,hab,one_div]
  rw [E] at H
  have H' := mul_le_mul_of_nonneg_left H hz.le
  have F : z*(A*g x⁻¹+B*g y⁻¹)=a*(x*g x⁻¹)+b*(y*g y⁻¹) := by dsimp [A,B];field_simp [hz.ne'];ring
  rw [F] at H'
  exact H'
theorem solution {ι κ:Type*} [Fintype ι] [Fintype κ]
    (f:ℝ→ℝ→ℝ) (hf:CC f) (p q:ι→ℝ) (r s:κ→ℝ)
    (hp:∀ i,0<p i) (_hq:∀ i,0<q i) (hr:∀ j,0<r j) (_hs:∀ j,0<s j) :
    CC (perspective f) ∧ divergence (perspective f) q p s r=divergence f p q r s := by
  constructor
  · constructor
    · intro u hu
      have H:=one_persp (fun t=>f t u⁻¹) (hf.1 _ (inv_pos.mpr hu))
      refine ⟨H.1,?_⟩
      intro a ha b hb t v ht hv htv
      have Q:=mul_le_mul_of_nonneg_left (H.2 ha hb ht hv htv) hu.le
      simp only [perspective,smul_eq_mul] at Q ⊢
      nlinarith only [Q]
    · intro u hu
      have H:=one_persp (f u⁻¹) (hf.2 _ (inv_pos.mpr hu))
      refine ⟨H.1,?_⟩
      intro a ha b hb t v ht hv htv
      have Q:=mul_le_mul_of_nonneg_left (H.2 ha hb ht hv htv) hu.le
      simp only [perspective,smul_eq_mul] at Q ⊢
      nlinarith only [Q]
  · unfold divergence perspective
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [inv_div,inv_div]
    field_simp [(hp i).ne',(hr j).ne']
#print axioms solution
end LeanMathProofs.Range0801_0850.N0847
