import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
/- Furuichi–Minculete, Entropy 23(5) (2021), Theorem 4, p.5,
   https://doi.org/10.3390/e23050514.
   All four order cases for the weighted Young difference d_p(a,b). -/
namespace LeanMathProofs.Range0801_0850.N0839
open Set
noncomputable def d (p a b:ℝ) := p*a+(1-p)*b-a^p*b^(1-p)
private theorem normalized (p x:ℝ) (hp:1/2≤p) (hp':p≤1) (hx:1≤x) :
    0≤(2*p-1)*(x-1)-x^p+x^(1-p) := by
  let F (t:ℝ) := (2*p-1)*(t-1)-t^p+t^(1-p)
  let G (t:ℝ) := (2*p-1)-p*t^(p-1)+(1-p)*t^(-p)
  have hF (t:ℝ) (ht:0<t) : HasDerivAt F (G t) t := by
    have A:HasDerivAt (fun y:ℝ=>y^p) (p*t^(p-1)) t := Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have B:HasDerivAt (fun y:ℝ=>y^(1-p)) ((1-p)*t^(1-p-1)) t := Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have C:=(((hasDerivAt_id t).sub_const 1).const_mul (2*p-1)).sub A |>.add B
    convert C using 1
    simp [F,G]
  have hG (t:ℝ) (ht:0<t) :
      HasDerivAt G (p*(1-p)*(t^(p-2)-t^(-p-1))) t := by
    have A:HasDerivAt (fun y:ℝ=>y^(p-1)) ((p-1)*t^(p-1-1)) t := Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have B:HasDerivAt (fun y:ℝ=>y^(-p)) ((-p)*t^(-p-1)) t := Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have C:=((A.const_mul p).const_sub (2*p-1)).add (B.const_mul (1-p))
    convert C using 1
    simp [G]
    ring_nf
  have hmG : MonotoneOn G (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t ht=>(hG t (by have : 1≤t := ht;linarith)).continuousAt.continuousWithinAt
    · intro t ht
      have H:1≤t := interior_subset ht
      exact (hG t (by linarith)).differentiableAt.differentiableWithinAt
    · intro t ht
      have H:1≤t := interior_subset ht
      rw [(hG t (by linarith)).deriv]
      have D := Real.rpow_le_rpow_of_exponent_le H (show -p-1≤p-2 by linarith)
      exact mul_nonneg (by nlinarith) (sub_nonneg.mpr D)
  have hG1 : G 1=0 := by simp [G];ring
  have hmF : MonotoneOn F (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t ht=>(hF t (by have : 1≤t := ht;linarith)).continuousAt.continuousWithinAt
    · intro t ht
      have H:1≤t := interior_subset ht
      exact (hF t (by linarith)).differentiableAt.differentiableWithinAt
    · intro t ht
      have H:1≤t := interior_subset ht
      rw [(hF t (by linarith)).deriv,←hG1]
      exact hmG (by simp) H H
  have H:=hmF (show (1:ℝ)∈Ici 1 by simp) hx hx
  simpa [F] using H
private theorem swap (p a b:ℝ) : d p a b=d (1-p) b a := by unfold d;rw [show 1-(1-p)=p by ring];ring
private theorem ge (p a b:ℝ) (hp:1/2≤p) (hp':p≤1) (hb:0<b) (hab:b≤a) :
    d (1-p) a b≤d p a b := by
  let x:=a/b
  have hx:1≤x := (le_div_iff₀ hb).mpr (by linarith)
  have hx':0<x := by linarith
  have E:a=x*b := by dsimp [x];field_simp
  have H:=mul_nonneg hb.le (normalized p x hp hp' hx)
  have A : a^p*b^(1-p)=b*x^p := by
    rw [E,Real.mul_rpow hx'.le hb.le,mul_assoc,←Real.rpow_add hb,show p+(1-p)=1 by ring,Real.rpow_one];ring
  have B : a^(1-p)*b^p=b*x^(1-p) := by
    rw [E,Real.mul_rpow hx'.le hb.le,mul_assoc,←Real.rpow_add hb,show 1-p+p=1 by ring,Real.rpow_one];ring
  unfold d
  rw [show 1-(1-p)=p by ring,A,B,E]
  nlinarith only [H]
theorem solution (a b p:ℝ) (ha:0<a) (hb:0<b) (hp:0≤p) (hp':p≤1) :
    ((1/2≤p∧b≤a ∨ p≤1/2∧a≤b) → d (1-p) a b≤d p a b) ∧
    ((p≤1/2∧b≤a ∨ 1/2≤p∧a≤b) → d p a b≤d (1-p) a b) := by
  have e:1-(1-p)=p := by ring
  constructor
  · rintro (⟨H,K⟩|⟨H,K⟩)
    · exact ge p a b H hp' hb K
    · have J:=ge (1-p) b a (by linarith) (by linarith) ha K
      rw [e] at J
      rw [swap (1-p) a b,swap p a b,e]
      exact J
  · rintro (⟨H,K⟩|⟨H,K⟩)
    · have J:=ge (1-p) a b (by linarith) (by linarith) hb K
      rwa [e] at J
    · rw [swap p a b,swap (1-p) a b,e]
      exact ge p b a H hp' ha K
#print axioms solution
end LeanMathProofs.Range0801_0850.N0839
