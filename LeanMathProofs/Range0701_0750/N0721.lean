import LeanMathProofs.Range0701_0750.N0722
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Fin
/- Grünwald and Páles, Results Math. 80 (2025), Theorem 4,
   https://doi.org/10.1007/s00025-025-02370-0.
   Comparison of Gini means for m variables implies comparison for n≤m. -/
namespace LeanMathProofs.Range0701_0750.N0721
open Finset Set LeanMathProofs.Range0701_0750.N0722
open scoped BigOperators
private theorem χ_nonneg (p q x:ℝ) (hx:1≤x) : 0≤χ p q x := by
  unfold χ
  split
  · exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg hx)
  · rename_i h
    rcases lt_or_gt_of_ne h with h|h
    · exact (div_nonneg_iff.mpr (Or.inr ⟨sub_nonpos.mpr (Real.rpow_le_rpow_of_exponent_le hx h.le),sub_nonpos.mpr h.le⟩))
    · exact div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hx h.le)) (sub_nonneg.mpr h.le)
private theorem χ_nonpos (p q x:ℝ) (hx:0<x) (hx':x≤1) : χ p q x≤0 := by
  unfold χ; split
  · exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hx.le _) (Real.log_nonpos hx.le hx')
  · rename_i h
    rcases lt_or_gt_of_ne h with h|h
    · exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_ge hx hx' h.le)) (sub_nonpos.mpr h.le)
    · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.rpow_le_rpow_of_exponent_ge hx hx' h.le)) (sub_nonneg.mpr h.le)
private theorem range_mem {ι:Type*} [Fintype ι] [Nonempty ι]
    {I : Set ℝ} (hI:OrdConnected I) (hpos:∀ x∈I,0<x) (p q:ℝ)
    (x:ι→ℝ) (hx:∀ i,x i∈I) : G p q x∈I := by
  obtain ⟨lo,_,hl⟩ := univ.exists_min_image x univ_nonempty
  obtain ⟨hi,_,hh⟩ := univ.exists_max_image x univ_nonempty
  have hL := (LeanMathProofs.Range0701_0750.N0722.solution x (fun i=>hpos _ (hx i)) p q (x lo) (hpos _ (hx lo))).1
  have hU := (LeanMathProofs.Range0701_0750.N0722.solution x (fun i=>hpos _ (hx i)) p q (x hi) (hpos _ (hx hi))).2.1
  apply hI.out (hx lo) (hx hi)
  constructor
  · apply hL.mpr
    exact sum_nonneg (fun i _=>χ_nonneg p q _ ((le_div_iff₀ (hpos _ (hx lo))).mpr (by simpa using hl i (mem_univ _))))
  · apply hU.mpr
    exact sum_nonpos (fun i _=>χ_nonpos p q _ (div_pos (hpos _ (hx i)) (hpos _ (hx hi)))
      ((div_le_iff₀ (hpos _ (hx hi))).mpr (by simpa using hh i (mem_univ _))))
def Compare (I : Set ℝ) (n:ℕ) (r s p q:ℝ) : Prop :=
  ∀ x : Fin (n+1)→ℝ,(∀ i,x i∈I) → G r s x≤G p q x
private theorem step {I : Set ℝ} (hI:OrdConnected I) (hpos:∀ x∈I,0<x)
    (r s p q:ℝ) (n:ℕ) (h:Compare I (n+1) r s p q) : Compare I n r s p q := by
  intro x hx
  let t := G r s x
  have htI : t∈I := range_mem hI hpos r s x hx
  have ht : 0<t := hpos _ htI
  let y : Fin (n+2)→ℝ := Fin.lastCases t x
  have hy (i:Fin (n+2)) : y i∈I := by
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simpa [y] using htI
    · simpa [y] using hx j
  have hfix (v w:ℝ) : (∑ i,χ v w (y i/t)) = ∑ i,χ v w (x i/t) := by
    rw [Fin.sum_univ_castSucc]
    simp [y,ht.ne',χ]
  have he : t=G r s y := by
    apply (LeanMathProofs.Range0701_0750.N0722.solution y (fun i=>hpos _ (hy i)) r s t ht).2.2.1.mpr
    rw [hfix]
    exact (LeanMathProofs.Range0701_0750.N0722.solution x (fun i=>hpos _ (hx i)) r s t ht).2.2.1.mp rfl
  have H := h y hy
  rw [←he] at H
  have H' := (LeanMathProofs.Range0701_0750.N0722.solution y (fun i=>hpos _ (hy i)) p q t ht).1.mp H
  rw [hfix] at H'
  exact (LeanMathProofs.Range0701_0750.N0722.solution x (fun i=>hpos _ (hx i)) p q t ht).1.mpr H'
theorem solution {I : Set ℝ} (hI:OrdConnected I) (hpos:∀ x∈I,0<x)
    (r s p q:ℝ) (n m:ℕ) (hnm:n≤m) (h:Compare I m r s p q) : Compare I n r s p q := by
  induction m with
  | zero =>
    have he : n=0 := by omega
    rw [he]
    exact h
  | succ m ih =>
    rcases eq_or_lt_of_le hnm with he|he
    · subst n; exact h
    · exact ih (by omega) (step hI hpos r s p q m h)
#print axioms solution
end LeanMathProofs.Range0701_0750.N0721
