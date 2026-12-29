import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
/- Bibi–Raza MIA27 (2024), Theorem6 p615 Eq(9).
 DOI 10.7153/mia-2024-27-42. Positive linear functional acting on a real function subspace. The
 weighted p,q-power masses are strictly positive so the ratios are defined. -/
namespace LeanMathProofs.Range1001_1050.N1045
open Real
noncomputable def specht (t:ℝ):ℝ:=if t=1 then 1 else exp (log t/(t-1)-1)/(log t/(t-1))
private theorem ratio_bound (t w:ℝ) (ht:0<t) (hw:0≤w) (hw1:w≤1):
    (1-w+w*t)/t^w≤specht t:=by
  by_cases h:t=1
  · subst t;simp [specht]
  · let u:=log t/(t-1)
    let A:=1-w+w*t
    have hu:0<u:=by
      rcases lt_or_gt_of_ne h with hlt|hgt
      · exact div_pos_of_neg_of_neg (log_neg ht hlt) (by linarith)
      · exact div_pos (log_pos hgt) (by linarith)
    have hA:0<A:=by
      by_cases hw0:w=0
      · simp [A,hw0]
      · unfold A
        have hwpos:0<w:=lt_of_le_of_ne hw (Ne.symm hw0)
        nlinarith [mul_pos hwpos ht]
    have he:u*(A-1)=w*log t:=by dsimp [u,A];field_simp [sub_ne_zero.mpr h ]; ring
    have H:=log_le_sub_one_of_pos (mul_pos hA hu)
    rw [log_mul hA.ne' hu.ne'] at H
    rw [specht,if_neg h]
    apply (log_le_log_iff (div_pos hA (rpow_pos_of_pos ht _)) (div_pos (exp_pos _) hu)).mp
    change log (A/t^w)≤log (exp (u-1)/u)
    rw [log_div hA.ne' (rpow_pos_of_pos ht _).ne',log_rpow ht,log_div (exp_pos _).ne' hu.ne',log_exp]
    nlinarith only [H,he]
private theorem reverse_mean (a b w:ℝ) (ha:0<a) (hb:0<b) (hw:0≤w) (hw1:w≤1):
    (1-w)*a+w*b≤specht (b/a)*a^(1-w)*b^w:=by
  have H:=ratio_bound (b/a) w (div_pos hb ha) hw hw1
  have HP:0<(b/a)^w:=rpow_pos_of_pos (div_pos hb ha) _
  have H':1-w+w*(b/a)≤specht (b/a)*(b/a)^w:=(div_le_iff₀ HP).mp H
  have K:=mul_le_mul_of_nonneg_right H' ha.le
  have EL:(1-w+w*(b/a))*a=(1-w)*a+w*b:=by field_simp
  have ER:(b/a)^w*a=a^(1-w)*b^w:=by
    rw [div_rpow hb.le ha.le]
    calc
      _=b^w*(a/a^w):=by ring
      _=a^(1-w)*b^w:=by rw [rpow_sub ha,rpow_one ]; ring
  rw [EL,mul_assoc,ER] at K
  linarith
private theorem symmetry (t:ℝ) (ht:0<t):specht (1/t)=specht t:=by
  by_cases h:t=1
  · simp [h,specht]
  · have h':1/t≠1:=by intro e;apply h;field_simp at e;linarith
    simp only [specht,if_neg h',if_neg h]
    have E:log (1/t)/(1/t-1)=t*(log t/(t-1)):=by rw [log_div one_ne_zero ht.ne',log_one];field_simp [ht.ne',sub_ne_zero.mpr h,sub_ne_zero.mpr (Ne.symm h) ]; ring
    rw [E]
    have hu:0<log t/(t-1):=by
      rcases lt_or_gt_of_ne h with H|H
      · exact div_pos_of_neg_of_neg (log_neg ht H) (by linarith)
      · exact div_pos (log_pos H) (by linarith)
    have F:t*(log t/(t-1))-1=log t+(log t/(t-1)-1) :=by field_simp [sub_ne_zero.mpr h ]; ring
    rw [F,exp_add,exp_log ht]
    have hn:log t≠0:=by
      intro e
      have H:log t/(t-1)=0:=by rw [e,zero_div]
      linarith
    field_simp [ht.ne',hn]
    ring

variable {ι:Type*} (S:Submodule ℝ (ι→ℝ))
theorem solution (A:S→ₗ[ℝ]ℝ) (hA:∀ x:S,(∀ i,0≤x.val i)→0≤A x)
    (p q:ℝ) (hp:1<p) (hq:1<q) (hs:1/p+1/q=1)
    (f g w:ι→ℝ) (hf:∀ i,0<f i) (hg:∀ i,0<g i) (hw:∀ i,0≤w i)
    (Fp Gq K:S) (hFp:∀ i,Fp.val i=w i*(f i)^p) (hGq:∀ i,Gq.val i=w i*(g i)^q)
    (HF:0<A Fp) (HG:0<A Gq)
    (hK:∀ i,K.val i=specht (A Gq*(f i)^p/(A Fp*(g i)^q))*w i*f i*g i) :
    (A Fp)^(1/p)*(A Gq)^(1/q)≤A K := by
  let U:=(A Fp)^(1/p)*(A Gq)^(1/q)
  have hU:0<U:=by dsimp [U];positivity
  have H (i:ι):0≤K.val i-U*(1/p/A Fp*Fp.val i+1/q/A Gq*Gq.val i):=by
    have h1:0<(f i)^p:=rpow_pos_of_pos (hf i) _
    have h2:0<(g i)^q:=rpow_pos_of_pos (hg i) _
    have P:=reverse_mean ((f i)^p/A Fp) ((g i)^q/A Gq) (1/q)
      (div_pos h1 HF) (div_pos h2 HG) (by positivity) (by
        have hP:0<1/p:=by positivity
        linarith)
    rw [show 1-1/q=1/p by linarith] at P
    have E:((g i)^q/A Gq)/((f i)^p/A Fp)=1/(A Gq*(f i)^p/(A Fp*(g i)^q)):=by field_simp; ring
    rw [E,symmetry _ (by positivity),div_rpow h1.le HF.le,div_rpow h2.le HG.le,
      ←rpow_mul (hf i).le,←rpow_mul (hg i).le,show p*(1/p)=1 by field_simp,
      show q*(1/q)=1 by field_simp,rpow_one,rpow_one] at P
    have Q:=mul_le_mul_of_nonneg_right P (mul_nonneg hU.le (hw i))
    rw [hFp,hGq,hK]
    have EL:(1/p*((f i)^p/A Fp)+1/q*((g i)^q/A Gq))*(U*w i)=
      U*(1/p/A Fp*(w i*(f i)^p)+1/q/A Gq*(w i*(g i)^q)):=by ring
    have ER:specht (A Gq*(f i)^p/(A Fp*(g i)^q))*(f i/(A Fp)^(1/p))*(g i/(A Gq)^(1/q))*(U*w i)=
      specht (A Gq*(f i)^p/(A Fp*(g i)^q))*w i*f i*g i:=by
      dsimp [U]
      field_simp
     ; ring
    rw [EL,ER] at Q
    linarith
  have P:=hA (K-U • ((1/p/A Fp) • Fp+(1/q/A Gq) • Gq)) (by intro i;exact H i)
  simp only [map_sub,map_add,map_smul,smul_eq_mul] at P
  rw [div_mul_cancel₀ _ HF.ne',div_mul_cancel₀ _ HG.ne',hs,mul_one] at P
  change U≤A K
  linarith
#print axioms solution
end LeanMathProofs.Range1001_1050.N1045
