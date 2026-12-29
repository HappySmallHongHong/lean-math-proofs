import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! Dorin Mărghidanu, On some means that refine AM–PM inequality (2024),
Romanian Mathematical Magazine, Proposition 4.
https://www.ssmrmh.ro/wp-content/uploads/2024/06/ON-SOME-MEANS-THAT-REFINE-AM-PM-INEQUALITY.pdf#page=3
-/
namespace LeanMathProofs.Range0151_0200.N0186
noncomputable def M (a b x : ℝ) : ℝ :=
    (Real.sqrt (a^2*x+b^2*(1-x))+Real.sqrt (b^2*x+a^2*(1-x)))/2

private theorem monot (a b x y : ℝ) (hx : 0≤x) (hxy : x≤y) (hy : y≤1/2) :
    M a b x≤M a b y := by
  have hx1 : 0≤1-x := by linarith
  have hy0 : 0≤y := hx.trans hxy
  have hy1 : 0≤1-y := by linarith
  let A := Real.sqrt (a^2*x+b^2*(1-x))
  let B := Real.sqrt (b^2*x+a^2*(1-x))
  let C := Real.sqrt (a^2*y+b^2*(1-y))
  let D := Real.sqrt (b^2*y+a^2*(1-y))
  have ha : 0≤A := Real.sqrt_nonneg _
  have hb : 0≤B := Real.sqrt_nonneg _
  have hc : 0≤C := Real.sqrt_nonneg _
  have hd : 0≤D := Real.sqrt_nonneg _
  have hA : A^2=a^2*x+b^2*(1-x) := Real.sq_sqrt (by positivity)
  have hB : B^2=b^2*x+a^2*(1-x) := Real.sq_sqrt (by positivity)
  have hC : C^2=a^2*y+b^2*(1-y) := Real.sq_sqrt (by positivity)
  have hD : D^2=b^2*y+a^2*(1-y) := Real.sq_sqrt (by positivity)
  have hp : (C*D)^2-(A*B)^2=(y-x)*(1-x-y)*(a^2-b^2)^2 := by
    rw [mul_pow,mul_pow,hA,hB,hC,hD]
    ring
  have hn : 0≤(y-x)*(1-x-y)*(a^2-b^2)^2 := by
    have : 0≤y-x := sub_nonneg.mpr hxy
    have : 0≤1-x-y := by linarith
    positivity
  have hprod : A*B≤C*D := by
    have hnon1 : 0≤A*B := by positivity
    have hnon2 : 0≤C*D := by positivity
    apply le_of_not_gt
    intro h
    have hpos := mul_pos (sub_pos.mpr h) (show 0<A*B+C*D by linarith)
    nlinarith only [hpos,hp,hn]
  have hsum : A+B≤C+D := by
    apply le_of_not_gt
    intro h
    have hbnd : 0≤C+D := by positivity
    have hp' := mul_pos (sub_pos.mpr h) (show 0<A+B+C+D by linarith)
    nlinarith only [hp',hA,hB,hC,hD,hprod]
  change (A+B)/2≤(C+D)/2
  linarith

private theorem reflect (a b x : ℝ) : M a b (1-x)=M a b x := by
  unfold M
  have h : 1-(1-x)=x := by ring
  rw [h]
  have h1 : a^2*(1-x)+b^2*x=b^2*x+a^2*(1-x) := by ring
  have h2 : b^2*(1-x)+a^2*x=a^2*x+b^2*(1-x) := by ring
  rw [h1,h2]
  ring

theorem solution (a b : ℝ) (_ha : 0≤a) (_hb : 0≤b) :
    ContinuousOn (M a b) (Set.Icc 0 1) ∧
    MonotoneOn (M a b) (Set.Icc 0 (1/2)) ∧
    AntitoneOn (M a b) (Set.Icc (1/2) 1) := by
  refine ⟨?_,?_,?_⟩
  · unfold M
    fun_prop
  · intro x hx y hy hxy
    exact monot a b x y hx.1 hxy hy.2
  · intro x hx y hy hxy
    have h := monot a b (1-y) (1-x) (by linarith [hy.2]) (by linarith) (by linarith [hx.1])
    simpa only [reflect] using h
#print axioms solution
end LeanMathProofs.Range0151_0200.N0186
