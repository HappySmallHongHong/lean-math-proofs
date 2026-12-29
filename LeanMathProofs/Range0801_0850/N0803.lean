import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic
/- Abramovich–Persson–Samko, MIA 17 (2014), Example 2, Eq. (2.19), p.1110,
   https://files.ele-math.com/articles/mia-17-82.pdf#page=6.
   Finite γ-quasiconvex Jensen refinement (general supporting slope C).
   Additional positivity under the conditions of Theorem 1. -/
namespace LeanMathProofs.Range0801_0850.N0803
open Set Finset
open scoped BigOperators
theorem solution {ι:Type*} [Fintype ι] (v w:ι→ℝ) (φ:ℝ→ℝ) (γ C:ℝ)
    (hv:∀ i,0≤v i) (hw:∀ i,0≤w i) (hs:∑ i,w i=1) (hγ:0≤γ)
    (hC:∀ y:ℝ,0≤y→φ y-φ (∑ i,w i*v i)≥C*(y-∑ i,w i*v i)) :
    let x:=∑ i,w i*v i
    let R:=φ x*((∑ i,w i*(v i)^γ)-x^γ)+C*(∑ i,w i*(v i)^γ*(v i-x))
    R≤(∑ i,w i*(v i)^γ*φ (v i))-x^γ*φ x ∧
    (0≤φ x→φ x≤C*x→0<x→0≤R) := by
  dsimp
  let x:=∑ i,w i*v i
  let R:=φ x*((∑ i,w i*(v i)^γ)-x^γ)+C*(∑ i,w i*(v i)^γ*(v i-x))
  change R≤(∑ i,w i*(v i)^γ*φ (v i))-x^γ*φ x ∧ _
  have hx:0≤x := sum_nonneg (fun i _=>mul_nonneg (hw i) (hv i))
  constructor
  · have H : ∀ i, w i*(v i)^γ*(φ x+C*(v i-x))≤w i*(v i)^γ*φ (v i) := by
      intro i
      have A:=hC (v i) (hv i)
      change φ (v i)-φ x≥C*(v i-x) at A
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (hw i) (Real.rpow_nonneg (hv i) _))
    have HH:=sum_le_sum (s:=univ) (fun i _=>H i)
    have E : (∑ i,w i*(v i)^γ*(φ x+C*(v i-x)))=(∑ i,w i*(v i)^γ)*φ x+C*(∑ i,w i*(v i)^γ*(v i-x)) := by
      calc
        _=(∑ i,(w i*(v i)^γ*φ x+C*(w i*(v i)^γ*(v i-x)))) := by apply sum_congr rfl;intro i _;ring
        _=_ := by rw [sum_add_distrib,←sum_mul,←mul_sum]
    rw [E] at HH
    dsimp [R]
    linarith
  · intro hφ hder hx'
    have A : 0≤∑ i,w i*(v i)^γ*(v i-x) := by
      have H : ∀ i, w i*x^γ*(v i-x)≤w i*(v i)^γ*(v i-x) := by
        intro i
        rcases le_total x (v i) with h|h
        · have P:=Real.rpow_le_rpow hx h hγ
          nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left P (hw i)) (sub_nonneg.mpr h)]
        · have P:=Real.rpow_le_rpow (hv i) h hγ
          exact mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left P (hw i)) (sub_nonpos.mpr h)
      have HH:=sum_le_sum (s:=univ) (fun i _=>H i)
      have E : (∑ i,w i*x^γ*(v i-x))=0 := by
        calc
          _=∑ i,x^γ*(w i*v i-w i*x) := by apply sum_congr rfl;intro i _;ring
          _=0 := by rw [←mul_sum,sum_sub_distrib,←sum_mul,hs,one_mul];change x^γ*(x-x)=0;ring
      rw [E] at HH
      exact HH
    have HJ := (convexOn_rpow (show 1≤1+γ by linarith)).map_sum_le (t:=univ) (fun i _=>hw i) hs (fun i _=>hv i)
    simp only [smul_eq_mul] at HJ
    change x^(1+γ)≤∑ i,w i*(v i)^(1+γ) at HJ
    have P (u:ℝ) (hu:0≤u) : u^(1+γ)=u*u^γ := by
      rw [Real.rpow_add_of_nonneg hu (by norm_num : 0≤(1:ℝ)) hγ,Real.rpow_one]
    rw [P x hx] at HJ
    have E : (∑ i,w i*(v i)^(1+γ))=x*(∑ i,w i*(v i)^γ)+(∑ i,w i*(v i)^γ*(v i-x)) := by
      rw [mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [P _ (hv i)]
      ring
    rw [E] at HJ
    have B := mul_le_mul_of_nonneg_left HJ hφ
    have D := mul_le_mul_of_nonneg_right hder A
    have H : 0≤x*R := by dsimp [R];nlinarith only [B,D]
    exact nonneg_of_mul_nonneg_right H hx'
#print axioms solution
end LeanMathProofs.Range0801_0850.N0803
