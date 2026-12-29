import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
/- R. Tınaztepe, JMI 17 (2023), Theorem 3, p.1642,
   https://files.ele-math.com/articles/jmi-17-107.pdf#page=4.
   Require a_m < 1 so the printed ratios are defined.
   Prove the equivalent logarithmic inequality and the product version. -/
namespace LeanMathProofs.Range0701_0750.N0739
open Set Finset
open scoped BigOperators
noncomputable def L (x : ℝ) := Real.log x-Real.log (1-x)
theorem logit_concave : ConcaveOn ℝ (Ioc 0 (1/2)) L := by
  have hd {x : ℝ} (hx : x∈Ioc (0:ℝ) (1/2)) : HasDerivAt L (1/x+1/(1-x)) x := by
    have H := (Real.hasDerivAt_log hx.1.ne').sub ((Real.hasDerivAt_log (show 1-x≠0 by linarith [hx.2])).comp x ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)))
    convert H using 1
    · simp [L]
  apply AntitoneOn.concaveOn_of_deriv (convex_Ioc _ _)
  · exact fun x hx => (hd hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    have hx' := interior_subset hx
    have hy' := interior_subset hy
    rw [(hd hx').deriv,(hd hy').deriv]
    have hden : ∀ t∈Ioc (0:ℝ) (1/2), 1/t+1/(1-t)=1/(t*(1-t)) := by
      intro t ht
      field_simp [ht.1.ne',show 1-t≠0 by linarith [ht.2]]
    rw [hden x hx',hden y hy']
    apply one_div_le_one_div_of_le (mul_pos hx'.1 (by linarith [hx'.2]))
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0≤1-x-y by linarith [hx'.2,hy'.2])]

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (a w : ι→ℝ) (m : ι)
    (hw : ∀ i,0<w i) (hs : ∑ i,w i=1) (ha : ∀ i,0<a i ∧ a i<1)
    (hm : 1/2≤a m) (ho : ∀ i≠m,a i≤1/2) :
    let b := fun i => if i=m then 1-a i else a i
    (∑ i,w i*L (a i)) ≤ 2*w m*L (a m)+L (∑ i,w i*b i) := by
  dsimp
  let b (i : ι) := if i=m then 1-a i else a i
  have hb (i : ι) : b i∈Ioc (0:ℝ) (1/2) := by
    unfold b; split
    · next h => subst i; exact ⟨by linarith [(ha m).2],by linarith⟩
    · next h => exact ⟨(ha i).1,ho i h⟩
  have H := logit_concave.le_map_sum (t:=univ) (w:=w) (p:=b) (fun i _=>(hw i).le) hs (fun i _=>hb i)
  simp only [smul_eq_mul] at H
  have he : (∑ i,w i*L (a i)) = 2*w m*L (a m)+(∑ i,w i*L (b i)) := by
    rw [←sum_erase_add _ _ (mem_univ m), ←sum_erase_add _ _ (mem_univ m)]
    have hrest : (∑ i∈univ.erase m,w i*L (a i)) = ∑ i∈univ.erase m,w i*L (b i) := by
      apply sum_congr rfl
      intro i hi
      simp [b, (mem_erase.mp hi).1]
    rw [hrest]
    simp [b,L,show 1-(1-a m)=a m by ring]
    ring
  change (∑ i,w i*L (a i))≤2*w m*L (a m)+L (∑ i,w i*b i)
  linarith
theorem product_solution {ι : Type*} [Fintype ι] [DecidableEq ι] (a w : ι→ℝ) (m : ι)
    (hw : ∀ i,0<w i) (hs : ∑ i,w i=1) (ha : ∀ i,0<a i ∧ a i<1)
    (hm : 1/2≤a m) (ho : ∀ i≠m,a i≤1/2) :
    let b := fun i => if i=m then 1-a i else a i
    (∏ i,(a i)^(w i))/(∏ i,(1-a i)^(w i)) ≤
      (a m)^(2*w m)/(1-a m)^(2*w m) *
      ((∑ i,w i*b i)/(∑ i,w i*(1-b i))) := by
  dsimp
  let b (i : ι) := if i=m then 1-a i else a i
  let B := ∑ i,w i*b i
  have hb (i : ι) : 0<b i ∧ b i<1 := by
    unfold b; split <;> rename_i h
    · subst i; constructor <;> linarith [(ha m).1,(ha m).2]
    · exact ha i
  have hB : 0<B := sum_pos (fun i _=>mul_pos (hw i) (hb i).1) ⟨m,mem_univ _⟩
  have hC : 0<(∑ i,w i*(1-b i)) := sum_pos (fun i _=>mul_pos (hw i) (by linarith [(hb i).2])) ⟨m,mem_univ _⟩
  have e : (∑ i,w i*(1-b i))=1-B := by simp [B,mul_sub,sum_sub_distrib,hs]
  have hP : 0<(∏ i,(a i)^(w i)) := prod_pos (fun i _=>Real.rpow_pos_of_pos (ha i).1 _)
  have hQ : 0<(∏ i,(1-a i)^(w i)) := prod_pos (fun i _=>Real.rpow_pos_of_pos (by linarith [(ha i).2]) _)
  have hm1 : 0<(a m)^(2*w m) := Real.rpow_pos_of_pos (ha m).1 _
  have hm2 : 0<(1-a m)^(2*w m) := Real.rpow_pos_of_pos (by linarith [(ha m).2]) _
  change (∏ i,(a i)^(w i))/(∏ i,(1-a i)^(w i)) ≤ (a m)^(2*w m)/(1-a m)^(2*w m)*(B/(∑ i,w i*(1-b i)))
  apply (Real.log_le_log_iff (div_pos hP hQ) (mul_pos (div_pos hm1 hm2) (div_pos hB hC))).mp
  rw [Real.log_div hP.ne' hQ.ne',Real.log_prod _ _ (fun i _=>(Real.rpow_pos_of_pos (ha i).1 _).ne'),Real.log_prod _ _ (fun i _=>(Real.rpow_pos_of_pos (show 0<1-a i by linarith [(ha i).2]) _).ne'),
    Real.log_mul (div_pos hm1 hm2).ne' (div_pos hB hC).ne', Real.log_div hm1.ne' hm2.ne', Real.log_rpow (ha m).1, Real.log_rpow (show 0<1-a m by linarith [(ha m).2]),Real.log_div hB.ne' hC.ne',e]
  have h1 : (∑ i,Real.log ((a i)^(w i))) = ∑ i,w i*Real.log (a i) := by
    apply sum_congr rfl
    intro i _
    rw [Real.log_rpow (ha i).1]
  have h2 : (∑ i,Real.log ((1-a i)^(w i))) = ∑ i,w i*Real.log (1-a i) := by
    apply sum_congr rfl
    intro i _
    rw [Real.log_rpow (show 0<1-a i by linarith [(ha i).2])]
  rw [h1,h2,←sum_sub_distrib]
  have E : (∑ i,(w i*Real.log (a i)-w i*Real.log (1-a i)))=∑ i,w i*L (a i) := by
    apply sum_congr rfl
    intro i _
    unfold L
    ring
  rw [E]
  have H := solution a w m hw hs ha hm ho
  change (∑ i,w i*L (a i))≤2*w m*L (a m)+L B at H
  change (∑ i,w i*L (a i)) ≤ 2*w m*(Real.log (a m)-Real.log (1-a m))+(Real.log B-Real.log (1-B)) at H
  linarith
#print axioms solution
#print axioms product_solution
end LeanMathProofs.Range0701_0750.N0739
