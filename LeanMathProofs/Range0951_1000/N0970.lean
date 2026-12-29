import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic
/- Nikolova–Varošanec, JMI12 (2018), Theorem 8 p332–333
   https://files.ele-math.com/articles/jmi-12-24.pdf#page=8.
   Cross Young inequality with ratio bounds and two isotonic functionals. -/
namespace LeanMathProofs.Range0951_1000.N0970
open Set
private theorem powerSum (a b p:ℝ) (ha:0≤a) (hb:0≤b) (hp:1≤p) :
    (a+b)^p≤(2:ℝ)^(p-1)*(a^p+b^p) := by
  have H:=(convexOn_rpow hp).2 (show a∈Ici 0 from ha) (show b∈Ici 0 from hb)
      (by norm_num :0≤(1/2:ℝ)) (by norm_num :0≤(1/2:ℝ)) (by norm_num :(1/2:ℝ)+1/2=1)
  simp only [smul_eq_mul] at H
  rw [show (1/2:ℝ)*a+(1/2:ℝ)*b=(a+b)/2 by ring,Real.div_rpow (add_nonneg ha hb) (by norm_num)] at H
  have ht:0<(2:ℝ)^p:=Real.rpow_pos_of_pos (by norm_num) _
  have A:=(div_le_iff₀ ht).mp H
  have E:(2:ℝ)^(p-1)=(2:ℝ)^p/2:=by rw [Real.rpow_sub (by norm_num),Real.rpow_one]
  rw [E]
  nlinarith only [A]
private theorem bounds (f g m M p q:ℝ) (hf:0<f) (hg:0<g) (hm:0<m) (hM:0<M)
    (hl:m≤f/g) (hu:f/g≤M) (hp:1≤p) (hq:1≤q) :
    f^p≤((2:ℝ)^(p-1)*M^p/(M+1)^p)*(f^p+g^p) ∧
    g^q≤((2:ℝ)^(q-1)/(m+1)^q)*(f^q+g^q) := by
  have H:0<M+1:=by linarith
  have K:0<m+1:=by linarith
  have A:f≤(M/(M+1))*(f+g):=by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ H).mpr
    have :=(div_le_iff₀ hg).mp hu
    nlinarith
  have B:g≤(1/(m+1))*(f+g):=by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ K).mpr
    have :=(le_div_iff₀ hg).mp hl
    nlinarith
  have C:=Real.rpow_le_rpow hf.le A (show 0≤p by linarith)
  have D:=Real.rpow_le_rpow hg.le B (show 0≤q by linarith)
  rw [Real.mul_rpow (div_nonneg hM.le H.le) (add_nonneg hf.le hg.le),Real.div_rpow hM.le H.le] at C
  rw [Real.mul_rpow (div_nonneg (by norm_num) K.le) (add_nonneg hf.le hg.le),Real.div_rpow (by norm_num) K.le,Real.one_rpow] at D
  constructor
  · have E:=mul_le_mul_of_nonneg_left (powerSum f g p hf.le hg.le hp)
      (div_nonneg (Real.rpow_nonneg hM.le p) (Real.rpow_nonneg H.le p))
    calc
      _≤_:=C
      _≤_:=E
      _=_:=by ring
  · have E:=mul_le_mul_of_nonneg_left (powerSum f g q hf.le hg.le hq)
      (div_nonneg (by norm_num :0≤(1:ℝ)) (Real.rpow_nonneg K.le q))
    calc
      _≤_:=D
      _≤_:=E
      _=_:=by ring
variable {ι:Type*} (S:Submodule ℝ (ι→ℝ))
theorem solution (A B:S→ₗ[ℝ]ℝ)
    (hA:∀ x:S,(∀ i,0≤x.val i)→0≤A x) (hB:∀ x:S,(∀ i,0≤x.val i)→0≤B x)
    (one f g U V:S) (m M p q:ℝ) (hm:0<m) (hM:0<M) (hpq:p.HolderConjugate q)
    (h:∀ i,0<f.val i∧0<g.val i∧m≤f.val i/g.val i∧f.val i/g.val i≤M)
    (h1:∀ i,one.val i=1)
    (hU:∀ i,U.val i=f.val i^p+g.val i^p) (hV:∀ i,V.val i=f.val i^q+g.val i^q) :
    A f*B g≤(2:ℝ)^(p-1)*M^p/(p*(M+1)^p)*A U*B one+
      (2:ℝ)^(q-1)/(q*(m+1)^q)*B V*A one := by
  let c:ℝ:=(2:ℝ)^(p-1)*M^p/(p*(M+1)^p)
  let d:ℝ:=(2:ℝ)^(q-1)/(q*(m+1)^q)
  have hp:0<p:=hpq.pos
  have hq:0<q:=hpq.symm.pos
  have P (i j:ι): f.val i*g.val j≤c*U.val i+d*V.val j:=by
    obtain ⟨hfi,hgi,hli,hui⟩:=h i
    obtain ⟨hfj,hgj,hlj,huj⟩:=h j
    have T:=Real.young_inequality_of_nonneg hfi.le hgj.le hpq
    have C:=(div_le_div_of_nonneg_right (bounds _ _ _ _ _ _ hfi hgi hm hM hli hui hpq.lt.le hpq.symm.lt.le).1 hp.le)
    have D:=(div_le_div_of_nonneg_right (bounds _ _ _ _ _ _ hfj hgj hm hM hlj huj hpq.lt.le hpq.symm.lt.le).2 hq.le)
    rw [hU,hV]
    have E:((2:ℝ)^(p-1)*M^p/(M+1)^p*(f.val i^p+g.val i^p))/p=c*(f.val i^p+g.val i^p):=by
      dsimp [c];field_simp [hp.ne',(Real.rpow_pos_of_pos (by linarith :0<M+1) p).ne'];ring
    have F:((2:ℝ)^(q-1)/(m+1)^q*(f.val j^q+g.val j^q))/q=d*(f.val j^q+g.val j^q):=by
      dsimp [d];field_simp [hq.ne',(Real.rpow_pos_of_pos (by linarith :0<m+1) q).ne'];ring
    rw [E] at C
    rw [F] at D
    linarith only [T,C,D]
  have K (j:ι):0≤c*A U+d*V.val j*A one-g.val j*A f:=by
    have T:=hA (c • U+(d*V.val j) • one-g.val j • f) (by
      intro i
      change 0≤c*U.val i+d*V.val j*one.val i-g.val j*f.val i
      rw [h1,mul_one]
      linarith only [P i j])
    simpa [map_smul,smul_eq_mul] using T
  have T:=hB ((c*A U) • one+(d*A one) • V-A f • g) (by
    intro j
    change 0≤c*A U*one.val j+d*A one*V.val j-A f*g.val j
    rw [h1,mul_one]
    nlinarith only [K j])
  simp only [map_smul,map_add,map_sub,smul_eq_mul] at T
  change A f*B g≤c*A U*B one+d*B V*A one
  nlinarith only [T]
#print axioms solution
end LeanMathProofs.Range0951_1000.N0970
