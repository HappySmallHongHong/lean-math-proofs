import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! Chesneau (2026), Some Contributions to Multiple-Variable Cyclic Inequalities, Theorem 1.
https://pisrt.org/psr-press/journals/oma/volume-10-2026-issue-2/some-contributions-to-multiple-variable-cyclic-inequalities/ -/
namespace LeanMathProofs.Range0251_0300.N0286
open scoped BigOperators
private theorem strict_amgm (r t : ℝ) (hr : 0<r) (ht : 0<t) (ht1 : t<1) (hne : r≠1) :
    r^t < (1-t)+t*r := by
  let w : Fin 2 → ℝ := ![1-t,t]
  let z : Fin 2 → ℝ := ![1,r]
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0<w i := by
    intro i _
    fin_cases i
    · dsimp [w]; linarith
    · exact ht
  have hsum : ∑ i : Fin 2,w i=1 := by simp [w,Fin.sum_univ_two]
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin 2)),0≤z i := by
    intro i _
    fin_cases i
    · norm_num [z]
    · exact hr.le
  have h := (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos Finset.univ w z hw hsum hz).2
    ⟨(0:Fin 2),Finset.mem_univ _,(1:Fin 2),Finset.mem_univ _,by simpa [z] using Ne.symm hne⟩
  simpa [Fin.prod_univ_two,Fin.sum_univ_two,w,z] using h
private theorem term_bound (x r lam p : ℝ) (hx : 0<x) (hr : 0<r) (hl : 0≤lam)
    (hp : 1≤p) (hp2 : p<2+lam) :
    let τ := (p-1)/(1+lam)
    (x - lam/(1+lam)*((1-τ)*x+τ*r) ≤ x^p/(x^(p-1)+lam*r^(p-1))) ∧
    (0<lam → 1<p → r≠x → x - lam/(1+lam)*((1-τ)*x+τ*r) < x^p/(x^(p-1)+lam*r^(p-1))) := by
  let s := r/x
  let τ := (p-1)/(1+lam)
  let β := lam/(1+lam)
  have hs : 0<s := by dsimp [s]; positivity
  have hden : 0<1+lam := by linarith
  have hτ : 0≤τ := div_nonneg (by linarith) hden.le
  have hτ1 : τ<1 := (div_lt_one hden).2 (by linarith)
  have hβ : 0≤β := div_nonneg hl hden.le
  have hβ1 : β≤1 := (div_le_one hden).2 (by linarith)
  have hgeom := Real.geom_mean_le_arith_mean2_weighted (w₁:=1-β) (w₂:=β) (p₁:=1) (p₂:=s^(p-1))
    (by linarith) hβ (by norm_num) (by positivity) (by ring)
  simp only [Real.one_rpow,one_mul,mul_one,← Real.rpow_mul hs.le] at hgeom
  have he : (1+lam)*((1-β)+β*s^(p-1))=1+lam*s^(p-1) := by dsimp [β]; field_simp [hden.ne']
  have h1 : (1+lam)*s^((p-1)*β)≤1+lam*s^(p-1) := by
    rw [← he]
    exact mul_le_mul_of_nonneg_left hgeom hden.le
  have he' : s^((p-1)*β)*s^τ=s^(p-1) := by
    rw [← Real.rpow_add hs]
    congr 1
    dsimp [τ,β]
    field_simp [hden.ne']
    ring
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0≤s^τ by positivity)
  have h2' : (1+lam)*s^(p-1)≤(1+lam*s^(p-1))*s^τ := by
    nlinarith only [h2,show (1+lam)*s^((p-1)*β)*s^τ=(1+lam)*s^(p-1) by rw [mul_assoc,he']]
  have hd : 0<1+lam*s^(p-1) := by positivity
  have hratio : s^(p-1)/(1+lam*s^(p-1))≤s^τ/(1+lam) := by
    apply (div_le_div_iff₀ hd hden).2
    nlinarith only [h2']
  have hA := Real.geom_mean_le_arith_mean2_weighted (w₁:=1-τ) (w₂:=τ) (p₁:=1) (p₂:=s)
    (by linarith) hτ (by norm_num) hs.le (by ring)
  simp at hA
  have hB : s^τ/(1+lam)≤((1-τ)+τ*s)/(1+lam) := div_le_div_of_nonneg_right hA hden.le
  have hC := mul_le_mul_of_nonneg_left (hratio.trans hB) (mul_nonneg hl hx.le)
  have hD : x^p/(x^(p-1)+lam*r^(p-1)) = x-lam*x*(s^(p-1)/(1+lam*s^(p-1))) := by
    have hs' : r=s*x := by dsimp [s]; field_simp
    rw [hs']
    rw [Real.mul_rpow hs.le hx.le]
    have hp' : x^p=x^(p-1)*x := by
      calc
        x^p = x^((p-1)+1) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hx,Real.rpow_one]
    rw [hp']
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hx _),ne_of_gt hd]
    ring
  have heR : x*((1-τ)+τ*s)=(1-τ)*x+τ*r := by dsimp [s]; field_simp [hx.ne']
  have heC : lam/(1+lam)*((1-τ)*x+τ*r)=lam*x*(((1-τ)+τ*s)/(1+lam)) := by rw [← heR]; ring
  change (x - lam/(1+lam)*((1-τ)*x+τ*r) ≤ _) ∧
    (0<lam → 1<p → r≠x → x-lam/(1+lam)*((1-τ)*x+τ*r)<_)
  rw [hD,heC]
  constructor
  · linarith
  · intro hla hpa hne
    have ht : 0<τ := div_pos (by linarith) hden
    have hsn : s≠1 := by
      intro hs1
      apply hne
      exact (div_eq_one_iff_eq hx.ne').1 hs1
    have hA' := strict_amgm s τ hs ht hτ1 hsn
    have hB' : s^τ/(1+lam)<((1-τ)+τ*s)/(1+lam) := div_lt_div_of_pos_right hA' hden
    have hC' := mul_lt_mul_of_pos_left (lt_of_le_of_lt hratio hB') (mul_pos hla hx)
    linarith
theorem solution {n : ℕ} (x r : Fin n → ℝ) (lam p : ℝ)
    (hx : ∀ i,0<x i) (hr : ∀ i,0<r i) (hl : 0≤lam) (hp : 1≤p) (hp2 : p<2+lam)
    (hs : ∑ i,r i≤∑ i,x i) :
    (∑ i,x i)/(1+lam) ≤ ∑ i,x i^p/(x i^(p-1)+lam*r i^(p-1)) := by
  let τ := (p-1)/(1+lam)
  have hτ : 0≤τ := div_nonneg (by linarith) (by positivity)
  have hden : 0<1+lam := by linarith
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (term_bound (x i) (r i) lam p (hx i) (hr i) hl hp hp2).1)
  change (∑ i : Fin n,(x i-lam/(1+lam)*((1-τ)*x i+τ*r i))) ≤ _ at h
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at h
  have hsum : (1-τ)*(∑ i,x i)+τ*(∑ i,r i)≤∑ i,x i := by nlinarith [mul_nonneg hτ (sub_nonneg.mpr hs)]
  have hb := mul_le_mul_of_nonneg_left hsum (show 0≤lam/(1+lam) by positivity)
  have he : (∑ i,x i)-lam/(1+lam)*(∑ i,x i)=(∑ i,x i)/(1+lam) := by field_simp [hden.ne']; ring
  linarith
theorem equality_iff {n : ℕ} (x r : Fin n → ℝ) (lam p : ℝ)
    (hx : ∀ i,0<x i) (hr : ∀ i,0<r i) (hl : 0≤lam) (hp : 1≤p) (hp2 : p<2+lam)
    (hs : ∑ i,r i≤∑ i,x i) :
    (∑ i,x i^p/(x i^(p-1)+lam*r i^(p-1)))=(∑ i,x i)/(1+lam) ↔
      p=1 ∨ lam=0 ∨ ∀ i,r i=x i := by
  constructor
  · intro heq
    by_cases hp1 : p=1
    · exact Or.inl hp1
    by_cases hl0 : lam=0
    · exact Or.inr (Or.inl hl0)
    refine Or.inr (Or.inr ?_)
    intro k
    by_contra! hne
    let τ := (p-1)/(1+lam)
    have hτ : 0≤τ := div_nonneg (by linarith) (by positivity)
    have hden : 0<1+lam := by linarith
    have h : (∑ i : Fin n,(x i-lam/(1+lam)*((1-τ)*x i+τ*r i))) <
        ∑ i,x i^p/(x i^(p-1)+lam*r i^(p-1)) := by
      apply Finset.sum_lt_sum
      · intro i _
        exact (term_bound (x i) (r i) lam p (hx i) (hr i) hl hp hp2).1
      · exact ⟨k,Finset.mem_univ _,(term_bound (x k) (r k) lam p (hx k) (hr k) hl hp hp2).2 (lt_of_le_of_ne hl (Ne.symm hl0)) (lt_of_le_of_ne hp (Ne.symm hp1)) hne⟩
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at h
    have hsum : (1-τ)*(∑ i,x i)+τ*(∑ i,r i)≤∑ i,x i := by nlinarith [mul_nonneg hτ (sub_nonneg.mpr hs)]
    have hb := mul_le_mul_of_nonneg_left hsum (show 0≤lam/(1+lam) by positivity)
    have he : (∑ i,x i)-lam/(1+lam)*(∑ i,x i)=(∑ i,x i)/(1+lam) := by field_simp [hden.ne']; ring
    linarith
  · intro h
    have hden : 0<1+lam := by linarith
    have he (u : ℝ) (hu : 0<u) : u^p=u^(p-1)*u := by
      calc
        u^p = u^((p-1)+1) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hu,Real.rpow_one]
    have hterm : ∀ i, x i^p/(x i^(p-1)+lam*r i^(p-1))=x i/(1+lam) := by
      intro i
      rcases h with rfl|rfl|h
      · simp
      · simp only [zero_mul,add_zero,add_zero,div_one,he (x i) (hx i)]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos (hx i) _)]
      · rw [h i,he (x i) (hx i),show x i^(p-1)+lam*x i^(p-1)=(1+lam)*x i^(p-1) by ring]
        field_simp [hden.ne',ne_of_gt (Real.rpow_pos_of_pos (hx i) _)]
        ring
    simp only [hterm,Finset.sum_div]
#print axioms equality_iff
#print axioms solution
end LeanMathProofs.Range0251_0300.N0286
