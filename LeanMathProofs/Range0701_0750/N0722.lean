import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/- Grünwald and Páles, Results Math. 80 (2025), Lemma 3,
   https://doi.org/10.1007/s00025-025-02370-0.
   Characterization by a divided-difference generator for every comparison. -/
namespace LeanMathProofs.Range0701_0750.N0722
open Finset
open scoped BigOperators
noncomputable def G {ι : Type*} [Fintype ι] (p q : ℝ) (x : ι→ℝ) :=
  if p=q then Real.exp ((∑ i,x i^p*Real.log (x i))/(∑ i,x i^p))
  else ((∑ i,x i^p)/(∑ i,x i^q))^(1/(p-q))
noncomputable def χ (p q t : ℝ) := if p=q then t^p*Real.log t else (t^p-t^q)/(p-q)
private theorem spos {ι : Type*} [Fintype ι] [Nonempty ι] (x:ι→ℝ) (hx:∀ i,0<x i) (p:ℝ) :
    0<∑ i,x i^p := sum_pos (fun i _=>Real.rpow_pos_of_pos (hx i) _) univ_nonempty
private theorem Gpos {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι→ℝ) (hx : ∀ i,0<x i) (p q:ℝ) : 0<G p q x := by
  unfold G; split
  · positivity
  · exact Real.rpow_pos_of_pos (div_pos (spos x hx p) (spos x hx q)) _
private theorem signs {ι : Type*} [Fintype ι] [Nonempty ι] (x:ι→ℝ) (hx:∀ i,0<x i)
    (p q t:ℝ) (ht:0<t) :
    (t≤G p q x ↔ 0≤∑ i,χ p q (x i/t)) ∧ (G p q x≤t ↔ (∑ i,χ p q (x i/t))≤0) := by
  let P := ∑ i,x i^p
  let Q := ∑ i,x i^q
  have hP : 0<P := spos x hx p
  have hQ : 0<Q := spos x hx q
  have htP : 0<t^p := Real.rpow_pos_of_pos ht _
  have htQ : 0<t^q := Real.rpow_pos_of_pos ht _
  by_cases he : p=q
  · subst q
    have hs : (∑ i,χ p p (x i/t))=((∑ i,x i^p*Real.log (x i))-P*Real.log t)/t^p := by
      simp only [χ,if_true]
      calc
        _ = ∑ i,(x i^p*Real.log (x i)-x i^p*Real.log t)/t^p := by
          apply sum_congr rfl; intro i _
          rw [Real.div_rpow (hx i).le ht.le,Real.log_div (hx i).ne' ht.ne']
          ring
        _ = _ := by rw [←sum_div,sum_sub_distrib,←sum_mul]
    rw [hs]
    simp only [G,if_true]
    constructor
    · rw [←Real.log_le_iff_le_exp ht,le_div_iff₀ hP,le_div_iff₀ htP]
      change Real.log t*P≤(∑ i,x i^p*Real.log (x i)) ↔ 0*t^p≤(∑ i,x i^p*Real.log (x i))-P*Real.log t
      constructor <;> intro H <;> linarith
    · rw [←Real.le_log_iff_exp_le ht,div_le_iff₀ hP,div_le_iff₀ htP]
      change (∑ i,x i^p*Real.log (x i))≤Real.log t*P ↔ (∑ i,x i^p*Real.log (x i))-P*Real.log t≤0*t^p
      constructor <;> intro H <;> linarith
  · have hs : (∑ i,χ p q (x i/t))=(P/t^p-Q/t^q)/(p-q) := by
      simp only [χ,if_neg he]
      rw [←sum_div,sum_sub_distrib]
      congr 1
      congr 1
      · rw [sum_div]
        apply sum_congr rfl; intro i _
        exact Real.div_rpow (hx i).le ht.le _
      · rw [sum_div]
        apply sum_congr rfl; intro i _
        exact Real.div_rpow (hx i).le ht.le _
    have htR : 0<t^(p-q) := Real.rpow_pos_of_pos ht _
    have e : t^(p-q)=t^p/t^q := Real.rpow_sub ht _ _
    have hratio : 0<P/Q := div_pos hP hQ
    have hlog : Real.log (G p q x)=Real.log (P/Q)/(p-q) := by
      simp only [G,if_neg he]
      rw [Real.log_rpow hratio]
      ring
    rw [hs]
    constructor
    · rw [←Real.log_le_log_iff ht (Gpos x hx p q), hlog]
      by_cases hpq : 0<p-q
      · rw [le_div_iff₀ hpq,le_div_iff₀ hpq]
        have E : Real.log t*(p-q)≤Real.log (P/Q) ↔ t^(p-q)≤P/Q := by
          rw [←Real.log_le_log_iff htR hratio,Real.log_rpow ht]; ring_nf
        rw [E,e,div_le_div_iff₀ htQ hQ,zero_mul,sub_nonneg,div_le_div_iff₀ htQ htP]
        ring_nf
      · have hneg : p-q<0 := lt_of_le_of_ne (le_of_not_gt hpq) (sub_ne_zero.mpr he)
        rw [le_div_iff_of_neg hneg,le_div_iff_of_neg hneg]
        have E : Real.log (P/Q)≤Real.log t*(p-q) ↔ P/Q≤t^(p-q) := by
          rw [←Real.log_le_log_iff hratio htR,Real.log_rpow ht]; ring_nf
        rw [E,e,div_le_div_iff₀ hQ htQ,zero_mul,sub_nonpos,div_le_div_iff₀ htP htQ]
        ring_nf
    · rw [←Real.log_le_log_iff (Gpos x hx p q) ht,hlog]
      by_cases hpq : 0<p-q
      · rw [div_le_iff₀ hpq,div_le_iff₀ hpq]
        have E : Real.log (P/Q)≤Real.log t*(p-q) ↔ P/Q≤t^(p-q) := by
          rw [←Real.log_le_log_iff hratio htR,Real.log_rpow ht]; ring_nf
        rw [E,e,div_le_div_iff₀ hQ htQ,zero_mul,sub_nonpos,div_le_div_iff₀ htP htQ]
        ring_nf
      · have hneg : p-q<0 := lt_of_le_of_ne (le_of_not_gt hpq) (sub_ne_zero.mpr he)
        rw [div_le_iff_of_neg hneg,div_le_iff_of_neg hneg]
        have E : Real.log t*(p-q)≤Real.log (P/Q) ↔ t^(p-q)≤P/Q := by
          rw [←Real.log_le_log_iff htR hratio,Real.log_rpow ht]; ring_nf
        rw [E,e,div_le_div_iff₀ htQ hQ,zero_mul,sub_nonneg,div_le_div_iff₀ htQ htP]
        ring_nf
theorem solution {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι→ℝ) (hx:∀ i,0<x i)
    (p q t:ℝ) (ht:0<t) :
    (t≤G p q x ↔ 0≤∑ i,χ p q (x i/t)) ∧
    (G p q x≤t ↔ (∑ i,χ p q (x i/t))≤0) ∧
    (t=G p q x ↔ (∑ i,χ p q (x i/t))=0) ∧
    (t<G p q x ↔ 0<∑ i,χ p q (x i/t)) ∧
    (G p q x<t ↔ (∑ i,χ p q (x i/t))<0) := by
  obtain ⟨h1,h2⟩ := signs x hx p q t ht
  exact ⟨h1,h2,by rw [le_antisymm_iff,le_antisymm_iff,h1,h2]; tauto,
    by simpa only [not_le] using not_congr h2,
    by simpa only [not_le] using not_congr h1⟩
#print axioms solution
end LeanMathProofs.Range0701_0750.N0722
