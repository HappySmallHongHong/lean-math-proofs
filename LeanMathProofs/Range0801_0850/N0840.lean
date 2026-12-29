import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic
/- Furuichi–Minculete, Entropy 23(5) (2021), Theorem 2 p.3–4,
   https://doi.org/10.3390/e23050514.
   Two-sided Young-gap estimate for a≥b>0, 0<p≤1. -/
namespace LeanMathProofs.Range0801_0850.N0840
open Set MeasureTheory intervalIntegral
private theorem normalized (p x:ℝ) (hp:0<p) (hp':p≤1) (hx:1≤x) :
    p*(x-1)*(1-x^(p-1))/2≤p*(x-1)-(x^p-1) ∧
    p*(x-1)-(x^p-1)≤p*(x-1)*(1-x^(p-1)) := by
  by_cases H:x=1
  · subst x;simp
  have hd:0<x-1 := sub_pos.mpr (lt_of_le_of_ne hx (Ne.symm H))
  let f (t:ℝ):ℝ := 1-t^(p-1)
  let f' (t:ℝ):ℝ := (1-p)*t^(p-2)
  have hf (t:ℝ) (ht:0<t) : HasDerivAt f (f' t) t := by
    have H:= (Real.hasDerivAt_rpow_const (p:=p-1) (x:=t) (Or.inl ht.ne')).const_sub (1:ℝ)
    convert H using 1
    · simp [f']
      ring
  have hf' (t:ℝ) (ht:0<t) : HasDerivAt f' ((1-p)*(p-2)*t^(p-3)) t := by
    have H:= (Real.hasDerivAt_rpow_const (p:=p-2) (x:=t) (Or.inl ht.ne')).const_mul (1-p)
    convert H using 1
    ring_nf
  have hcont : ContinuousOn f (Icc 1 x) := fun t ht=>(hf t (by have :1≤t:=ht.1;linarith)).continuousAt.continuousWithinAt
  have hconc : ConcaveOn ℝ (Icc 1 x) f := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) hcont
    · intro t ht
      have ht': t∈Icc (1:ℝ) x := interior_subset ht
      exact (hf t (by have := ht'.1;linarith)).hasDerivWithinAt
    · intro t ht
      have ht': t∈Icc (1:ℝ) x := interior_subset ht
      exact (hf' t (by have := ht'.1;linarith)).hasDerivWithinAt
    · intro t ht
      have ht': t∈Icc (1:ℝ) x := interior_subset ht
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (Real.rpow_nonneg (by have := ht'.1;linarith) _)
  have hm : MonotoneOn f (Icc 1 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont
    · intro t ht
      have ht': t∈Icc (1:ℝ) x := interior_subset ht
      exact (hf t (by have := ht'.1;linarith)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht': t∈Icc (1:ℝ) x := interior_subset ht
      rw [(hf t (by have := ht'.1;linarith)).deriv]
      exact mul_nonneg (by linarith) (Real.rpow_nonneg (by have := ht'.1;linarith) _)
  let line (t:ℝ) := ((t-1)/(x-1))*f x
  have hline : ∀ t∈Icc (1:ℝ) x,line t≤f t := by
    intro t ht
    let s:ℝ := (t-1)/(x-1)
    have hs:0≤s := div_nonneg (by have := ht.1;linarith) hd.le
    have hs':s≤1 := (div_le_one hd).mpr (by have := ht.2;linarith)
    have HH:=hconc.2 (show (1:ℝ)∈Icc 1 x from ⟨le_rfl,hx⟩) (show x∈Icc 1 x from ⟨hx,le_rfl⟩) (sub_nonneg.mpr hs') hs (by ring : 1-s+s=1)
    simp only [smul_eq_mul] at HH
    have E:(1-s)*1+s*x=t := by dsimp [s];field_simp [hd.ne'];ring
    rw [E] at HH
    simpa [f,line,s] using HH
  have hf0 : IntervalIntegrable f volume 1 x := hcont.intervalIntegrable_of_Icc hx
  have hl0 : IntervalIntegrable line volume 1 x := by
    apply Continuous.intervalIntegrable
    unfold line
    fun_prop
  have hc0 : IntervalIntegrable (fun _:ℝ=>f x) volume 1 x := intervalIntegrable_const
  have L := intervalIntegral.integral_mono_on hx hl0 hf0 hline
  have U := intervalIntegral.integral_mono_on hx hf0 hc0 (fun t ht=>hm ht ⟨hx,le_rfl⟩ ht.2)
  have EI : (∫ t in (1:ℝ)..x,f t) = x-1-(x^p-1)/p := by
    have H:IntervalIntegrable (fun t:ℝ=>t^(p-1)) volume 1 x := by
      apply ContinuousOn.intervalIntegrable_of_Icc hx
      exact fun t ht=>(Real.hasDerivAt_rpow_const (p:=p-1) (x:=t) (Or.inl (by have := ht.1;linarith))).continuousAt.continuousWithinAt
    unfold f
    rw [intervalIntegral.integral_sub intervalIntegrable_const H,intervalIntegral.integral_const,integral_rpow (Or.inl (by linarith : -1<p-1)),show p-1+1=p by ring,Real.one_rpow]
    simp [smul_eq_mul]
  have EL : (∫ t in (1:ℝ)..x,line t)=(x-1)*f x/2 := by
    have E : line=(fun t:ℝ=>(f x/(x-1))*(t-1)) := by funext t;dsimp [line];ring
    have hId : IntervalIntegrable (fun t:ℝ=>t) volume 1 x := continuous_id.intervalIntegrable 1 x
    have hOne : IntervalIntegrable (fun _:ℝ=>(1:ℝ)) volume 1 x := intervalIntegrable_const
    rw [E,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hId hOne,integral_id,intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    field_simp [hd.ne'];ring
  rw [EI,EL] at L
  rw [EI,intervalIntegral.integral_const] at U
  simp only [smul_eq_mul] at U
  have L' := mul_le_mul_of_nonneg_left L hp.le
  have U' := mul_le_mul_of_nonneg_left U hp.le
  have E : p*(x-1-(x^p-1)/p)=p*(x-1)-(x^p-1) := by field_simp [hp.ne'];ring
  rw [E] at L' U'
  dsimp [f] at L' U'
  exact ⟨by nlinarith only [L'],by nlinarith only [U']⟩

theorem solution (a b p:ℝ) (hb:0<b) (hab:b≤a) (hp:0<p) (hp':p≤1) :
    p*(a-b)*(a^(1-p)-b^(1-p))/(2*a^(1-p))≤p*a+(1-p)*b-a^p*b^(1-p) ∧
    p*a+(1-p)*b-a^p*b^(1-p)≤p*(a-b)*(a^(1-p)-b^(1-p))/a^(1-p) := by
  let x:=a/b
  have hx:1≤x := (le_div_iff₀ hb).mpr (by linarith)
  have hx0:0<x := by linarith
  have ha:0<a := hb.trans_le hab
  have E:a=x*b := by dsimp [x];field_simp
  have A:a^p*b^(1-p)=b*x^p := by
    rw [E,Real.mul_rpow hx0.le hb.le,mul_assoc,←Real.rpow_add hb,show p+(1-p)=1 by ring,Real.rpow_one];ring
  have B:x^(p-1)=b^(1-p)/a^(1-p) := by
    dsimp [x]
    rw [Real.div_rpow ha.le hb.le,show p-1=-(1-p) by ring,Real.rpow_neg ha.le,Real.rpow_neg hb.le]
    field_simp [(Real.rpow_pos_of_pos ha _).ne',(Real.rpow_pos_of_pos hb _).ne']
  have ⟨L,U⟩:=normalized p x hp hp' hx
  have L' := mul_le_mul_of_nonneg_left L hb.le
  have U' := mul_le_mul_of_nonneg_left U hb.le
  rw [B] at L' U'
  have C:b*(p*(x-1)-(x^p-1))=p*a+(1-p)*b-a^p*b^(1-p) := by rw [A,E];ring
  rw [C] at L' U'
  have D : b*(p*(x-1)*(1-b^(1-p)/a^(1-p))/2)=p*(a-b)*(a^(1-p)-b^(1-p))/(2*a^(1-p)) := by
    rw [E];field_simp [(Real.rpow_pos_of_pos (mul_pos hx0 hb) _).ne'];ring
  have F : b*(p*(x-1)*(1-b^(1-p)/a^(1-p)))=p*(a-b)*(a^(1-p)-b^(1-p))/a^(1-p) := by
    rw [E];field_simp [(Real.rpow_pos_of_pos (mul_pos hx0 hb) _).ne'];ring
  rw [D] at L'
  rw [F] at U'
  exact ⟨L',U'⟩
#print axioms solution
end LeanMathProofs.Range0801_0850.N0840
