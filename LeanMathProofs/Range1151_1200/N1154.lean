import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic
/- Yonghui Ren, JMI19 (2025), Theorem3.1 pp1386–1387,
 DOI 10.7153/jmi-2025-19-87, Eqs(3.1)–(3.2).
 Increasing convex post-composition and both endpoint refinements. -/
namespace LeanMathProofs.Range1151_1200.N1154
open Set
private theorem comparison (F:ℝ→ℝ) (I:Set ℝ) (hF:ConvexOn ℝ I F) (hm:MonotoneOn F I)
    (u v a b:ℝ) (hu:u∈I) (hv:v∈I) (ha:a∈I) (hb:b∈I)
    (hua:u≤a) (hva:v≤a) (hba:b≤a) (hs:u+v≤a+b):
    F u+F v≤F a+F b:=by
  by_cases h:u≤b
  · linarith [hm hu hb h,hm hv ha hva]
  by_cases h':v≤b
  · linarith [hm hv hb h',hm hu ha hua]
  have H:0<a-b:=by linarith
  let p:=(u-b)/(a-b)
  let q:=(v-b)/(a-b)
  have hp:0≤p:=by dsimp [p];exact div_nonneg (by linarith) H.le
  have hq:0≤q:=by dsimp [q];exact div_nonneg (by linarith) H.le
  have hp1:p≤1:=(div_le_one H).mpr (by linarith)
  have hq1:q≤1:=(div_le_one H).mpr (by linarith)
  have E1:p*a+(1-p)*b=u:=by dsimp [p];field_simp;ring
  have E2:q*a+(1-q)*b=v:=by dsimp [q];field_simp;ring
  have L1:=hF.2 ha hb hp (sub_nonneg.mpr hp1) (by ring:p+(1-p)=1)
  have L2:=hF.2 ha hb hq (sub_nonneg.mpr hq1) (by ring:q+(1-q)=1)
  simp only [smul_eq_mul,E1,E2] at L1 L2
  have Hpq:p+q≤1:=by dsimp [p,q];rw [←add_div];apply (div_le_one H).mpr;linarith
  linarith only [L1,L2,mul_nonneg (sub_nonneg.mpr Hpq) (sub_nonneg.mpr (hm hb ha hba))]
def chord (f:ℝ→ℝ) (t:ℝ):ℝ:=(1-t)*f 0+t*f 1
private theorem chord_bound (f:ℝ→ℝ) (hf:ConvexOn ℝ (Icc (0:ℝ) 1) f) (t:ℝ) (ht:t∈Icc (0:ℝ) 1):f t≤chord f t:=by
  simpa [chord,smul_eq_mul] using hf.2 (by norm_num:(0:ℝ)∈Icc 0 1) (by norm_num:(1:ℝ)∈Icc 0 1)
    (sub_nonneg.mpr ht.2) ht.1 (by ring:1-t+t=1)
private theorem three (f:ℝ→ℝ) (hf:ConvexOn ℝ (Icc (0:ℝ) 1) f)
    (t w:ℝ) (ht:t∈Icc (0:ℝ) 1) (hw:w∈Icc (0:ℝ) 1):
    f (w*t)≤(1-w)*f 0+w*f t :=by
  simpa [smul_eq_mul] using hf.2 (by norm_num:(0:ℝ)∈Icc 0 1) ht (sub_nonneg.mpr hw.2) hw.1 (by ring:1-w+w=1)
noncomputable def lowerA (f:ℝ→ℝ) (m η:ℝ):ℝ:=η*((m-1)*f 0+f 1)
noncomputable def lowerB (f:ℝ→ℝ) (m η:ℝ):ℝ:=m*η*f (1/m)
noncomputable def upperA (f:ℝ→ℝ) (m η:ℝ):ℝ:=(1-η)*f 0+(1-(m-1)*η)*f 1+m*η*f (1-1/m)
noncomputable def upperB (f:ℝ→ℝ):ℝ:=2*f (1/2)
private theorem endpoint (f F:ℝ→ℝ) (I:Set ℝ) (hf:ConvexOn ℝ (Icc (0:ℝ) 1) f)
    (hn:∀ t∈Icc (0:ℝ) 1,0≤f t) (hF:ConvexOn ℝ I F) (hm:MonotoneOn F I)
    (m η:ℝ) (hM:1≤m) (hη:η∈Icc (0:ℝ) (1/m))
    (h1:f η∈I) (h2:chord f η∈I) (h3:lowerA f m η∈I) (h4:lowerB f m η∈I)
    (h5:upperA f m η∈I) (h6:upperB f∈I):
    F (lowerA f m η)-F (lowerB f m η)≤F (chord f η)-F (f η) ∧
    F (chord f η)-F (f η)≤F (upperA f m η)-F (upperB f) :=by
  have hm0:0<m:=by linarith
  have ht:1/m∈Icc (0:ℝ) 1:=⟨by positivity,(div_le_one hm0).mpr hM⟩
  have ht':1-1/m∈Icc (0:ℝ) 1:=⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hη':η∈Icc (0:ℝ) 1:=⟨hη.1,hη.2.trans ht.2⟩
  have hw:(m*η)∈Icc (0:ℝ) 1:=⟨mul_nonneg hm0.le hη.1,by nlinarith [(le_div_iff₀ hm0).mp hη.2]⟩
  have n0:=hn 0 (by norm_num)
  have n1:=hn 1 (by norm_num)
  have L1:=chord_bound f hf η hη'
  have L2:lowerB f m η≤lowerA f m η:=by
    have H:=mul_le_mul_of_nonneg_left (chord_bound f hf (1/m) ht) hw.1
    unfold lowerA lowerB chord at *
    convert H using 1
    field_simp
    ring
  have L3:lowerA f m η≤chord f η:=by unfold lowerA chord;nlinarith [mul_nonneg (sub_nonneg.mpr hw.2) n0]
  have L4:f η+lowerA f m η≤chord f η+lowerB f m η:=by
    have H:=three f hf (1/m) (m*η) ht hw
    rw [show m*η*(1/m)=η by field_simp] at H
    unfold lowerA lowerB chord
    linarith only [H]
  have LL:=comparison F I hF hm (f η) (lowerA f m η) (chord f η) (lowerB f m η)
    h1 h3 h2 h4 L1 L3 (L2.trans L3) L4
  have R1:chord f η≤upperA f m η:=by
    unfold chord upperA
    nlinarith [mul_nonneg (sub_nonneg.mpr hw.2) n1,mul_nonneg hw.1 (hn _ ht')]
  have R2:upperB f≤upperA f m η:=by
    -- Group the positive-weight contribution of f(1) and f(1−1/m).
    let w:ℝ:=m*η/(1+η)
    have hden:0<1+η:=by linarith [hη.1]
    have hw':w∈Icc (0:ℝ) 1:=⟨by dsimp [w];exact div_nonneg hw.1 hden.le,(div_le_one hden).mpr (by linarith [hw.2,hη.1])⟩
    have H:=hf.2 (by norm_num:(1:ℝ)∈Icc 0 1) ht' (sub_nonneg.mpr hw'.2) hw'.1 (by ring:1-w+w=1)
    simp only [smul_eq_mul,mul_one] at H
    let t:ℝ:=1/(1+η)
    have Et:(1-w)+w*(1-1/m)=t:=by dsimp [w,t];field_simp;ring
    rw [Et] at H
    have ht2:t∈Icc (0:ℝ) 1:=⟨by dsimp [t];positivity,(div_le_one hden).mpr (by linarith [hη.1])⟩
    have H2:=three f hf t ((1+η)/2) ht2 ⟨by linarith [hη.1],by linarith [hη'.2]⟩
    rw [show (1+η)/2*t=1/2 by dsimp [t];field_simp;ring] at H2
    have P:=mul_le_mul_of_nonneg_left H hden.le
    have W:(1+η)*w=m*η:=by dsimp [w];field_simp
    have E:(1+η)*((1-w)*f 1+w*f (1-1/m))=(1-(m-1)*η)*f 1+m*η*f (1-1/m):=calc
      _=(1+η)*f 1-((1+η)*w)*f 1+((1+η)*w)*f (1-1/m):=by ring
      _=_:=by rw [W];ring
    rw [E] at P
    unfold upperB upperA
    linarith only [H2,P]
  have R3:chord f η+upperB f≤upperA f m η+f η:=by
    have H:=hf.2 (by norm_num:(1:ℝ)∈Icc 0 1) ht' (sub_nonneg.mpr hw.2) hw.1 (by ring:1-m*η+m*η=1)
    simp only [smul_eq_mul,mul_one] at H
    rw [show 1-m*η+m*η*(1-1/m)=1-η by field_simp;ring] at H
    have H2:=hf.2 hη' (show 1-η∈Icc (0:ℝ) 1 from ⟨by linarith [hη'.2],by linarith [hη'.1]⟩)
       (show 0≤(1/2:ℝ) by norm_num) (show 0≤(1/2:ℝ) by norm_num) (by norm_num:(1/2:ℝ)+1/2=1)
    simp only [smul_eq_mul] at H2
    rw [show (1/2:ℝ)*η+(1/2)*(1-η)=1/2 by ring] at H2
    unfold chord upperA upperB
    linarith only [H,H2]
  have RR:=comparison F I hF hm (chord f η) (upperB f) (upperA f m η) (f η)
    h2 h6 h5 h1 R1 R2 (L1.trans R1) R3
  exact ⟨by linarith,by linarith⟩

theorem solution (f F:ℝ→ℝ) (I:Set ℝ) (hf:ConvexOn ℝ (Icc (0:ℝ) 1) f)
    (hn:∀ t∈Icc (0:ℝ) 1,0≤f t) (hF:ConvexOn ℝ I F) (hm:MonotoneOn F I)
    (m:ℕ) (hm0:0<m) (η:ℝ) :
    (∀ (_:η∈Icc (0:ℝ) (1/(m:ℝ))),
      f η∈I→chord f η∈I→lowerA f m η∈I→lowerB f m η∈I→upperA f m η∈I→upperB f∈I→
      F (lowerA f m η)-F (lowerB f m η)≤F (chord f η)-F (f η) ∧
      F (chord f η)-F (f η)≤F (upperA f m η)-F (upperB f)) ∧
    (∀ (_:η∈Icc (1-1/(m:ℝ)) 1),
      f η∈I→chord f η∈I→lowerA (fun t=>f (1-t)) m (1-η)∈I→
      lowerB (fun t=>f (1-t)) m (1-η)∈I→upperA (fun t=>f (1-t)) m (1-η)∈I→upperB f∈I→
      F (lowerA (fun t=>f (1-t)) m (1-η))-F (lowerB (fun t=>f (1-t)) m (1-η))≤F (chord f η)-F (f η) ∧
      F (chord f η)-F (f η)≤F (upperA (fun t=>f (1-t)) m (1-η))-F (upperB f)) :=by
  have hM:1≤(m:ℝ):=by exact_mod_cast hm0
  constructor
  · intro hη
    exact endpoint f F I hf hn hF hm m η hM hη
  · intro hη h1 h2 h3 h4 h5 h6
    let g:=fun t:ℝ=>f (1-t)
    have hg:ConvexOn ℝ (Icc (0:ℝ) 1) g:=by
      refine ⟨convex_Icc _ _,?_⟩
      intro x hx y hy a b ha hb hab
      have H:=hf.2 (show 1-x∈Icc (0:ℝ) 1 from ⟨by linarith [hx.2],by linarith [hx.1]⟩)
        (show 1-y∈Icc (0:ℝ) 1 from ⟨by linarith [hy.2],by linarith [hy.1]⟩) ha hb hab
      simp only [smul_eq_mul] at H ⊢
      dsimp [g]
      rw [show a*(1-x)+b*(1-y)=1-(a*x+b*y) by linarith] at H
      exact H
    have gn:∀ t∈Icc (0:ℝ) 1,0≤g t:=fun t ht=>hn _ ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have E:g (1-η)=f η:=by dsimp [g];congr 1;ring
    have E2:chord g (1-η)=chord f η:=by unfold chord;dsimp [g];norm_num;ring
    have E3:upperB g=upperB f:=by unfold upperB;dsimp [g];norm_num
    have H:=endpoint g F I hg gn hF hm m (1-η) hM
      ⟨by linarith [hη.2],by linarith [hη.1]⟩ (by rwa [E]) (by rwa [E2]) h3 h4 h5 (by rwa [E3])
    rwa [E,E2,E3] at H
#print axioms solution
end LeanMathProofs.Range1151_1200.N1154
