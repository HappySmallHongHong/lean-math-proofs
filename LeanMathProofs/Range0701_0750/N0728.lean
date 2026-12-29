import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic
/- G. J. O. Jameson, Meaningful and co-meaningful sequences,
   MIA 23 (2020), Proposition 1 p.1473,
   https://files.ele-math.com/articles/mia-23-105.pdf#page=5. -/
namespace LeanMathProofs.Range0701_0750.N0728
open Finset Set
open scoped BigOperators
noncomputable def D (a : ℕ→ℝ) (n : ℕ) := (∑ i∈range (n+1),a i)/((n+1:ℕ):ℝ)
theorem solution (a:ℕ→ℝ) (ha:∀ n,0≤a n) (_hpos:∀ n>0,0<a n) (hm:Monotone a)
    (hnc:∃ k,a 0<a k)
    (hco:∀ f : ℝ→ℝ, ConvexOn ℝ (Ici 0) f →
      ∀ n≥1, (∑ i∈range (n+2),f (a i/D a (n+1)))/((n+2:ℕ):ℝ) ≤
      (∑ i∈range (n+1),f (a i/D a n))/((n+1:ℕ):ℝ)) : a 0=0 := by
  by_contra hne
  have h0 : 0<a 0 := lt_of_le_of_ne (ha 0) (Ne.symm hne)
  have hD (n:ℕ) : 0<D a n := by
    unfold D
    exact div_pos (sum_pos (fun i _=>h0.trans_le (hm (Nat.zero_le i))) ⟨0,mem_range.mpr (by omega)⟩) (by positivity)
  obtain ⟨k,hk⟩ := hnc
  let n := max k 2
  have hn : 1≤n-1 := by dsimp [n]; omega
  have hnpos : 0<n := by dsimp [n]; omega
  have hna : a 0<a n := hk.trans_le (hm (le_max_left _ _))
  have hstrict : ∑ i∈range n,a i < (n:ℝ)*a n := by
    calc
      _ < ∑ i∈range n,a n := by
        apply sum_lt_sum
        · intro i hi; exact hm (mem_range.mp hi).le
        · exact ⟨0,mem_range.mpr hnpos,hna⟩
      _ = _ := by simp
  have hDn : D a (n-1)<D a n := by
    unfold D
    rw [show n-1+1=n by omega,sum_range_succ]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    push_cast
    nlinarith
  let f (x:ℝ) := max (a 0/D a (n-1)-x) 0
  have hf : ConvexOn ℝ (Ici 0) f := by
    refine ⟨convex_Ici _,?_⟩
    intro x _ y _ u v hu hv huv
    simp only [smul_eq_mul,f]
    apply max_le
    · have H1 := mul_le_mul_of_nonneg_left (le_max_left (a 0/D a (n-1)-x) 0) hu
      have H2 := mul_le_mul_of_nonneg_left (le_max_left (a 0/D a (n-1)-y) 0) hv
      have H3 : (u+v)*(a 0/D a (n-1))=a 0/D a (n-1) := by rw [huv,one_mul]
      nlinarith
    · positivity
  have hf0 : ∀ i,f (a i/D a (n-1))=0 := by
    intro i
    apply max_eq_right
    have H := div_le_div_of_nonneg_right (hm (Nat.zero_le i)) (hD (n-1)).le
    linarith
  have H := hco f hf (n-1) hn
  rw [show n-1+1=n by omega,show n-1+2=n+1 by omega] at H
  simp only [hf0,sum_const_zero,zero_div] at H
  have hsum : 0 < ∑ i∈range (n+1),f (a i/D a n) := by
    have hfirst : 0<f (a 0/D a n) := by
      dsimp [f]
      apply lt_max_of_lt_left
      have hd := div_lt_div_of_pos_left h0 (hD (n-1)) hDn
      linarith
    exact hfirst.trans_le (single_le_sum (f:=fun i=>f (a i/D a n)) (fun i _=>le_max_right _ _) (mem_range.mpr (show 0<n+1 by omega)))
  have hfpos := div_pos hsum (show 0<((n+1:ℕ):ℝ) by positivity)
  linarith
#print axioms solution
end LeanMathProofs.Range0701_0750.N0728
