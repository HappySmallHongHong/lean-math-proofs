import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/- M. K. Shihab and P. A. Kluza, JMI 19 (2025), Lemma 3.1 Eq.(8),
   https://files.ele-math.com/articles/jmi-19-73.pdf#page=5.
   No regularity hypothesis: midpoint geometric convex implies finite equal-weight
   geometric Jensen. Work in logarithms, using doubling and padding. -/
namespace LeanMathProofs.Range0751_0800.N0794
open Finset
open scoped BigOperators
private theorem finiteJensen (g:ℝ→ℝ) (h:∀ x y,g ((x+y)/2)≤(g x+g y)/2)
    (n:ℕ) (hn:0<n) (a:ℕ→ℝ) :
    g ((∑ i∈range n,a i)/(n:ℝ))≤(∑ i∈range n,g (a i))/(n:ℝ) := by
  let P (n:ℕ) := ∀ a:ℕ→ℝ, g ((∑ i∈range n,a i)/(n:ℝ))≤(∑ i∈range n,g (a i))/(n:ℝ)
  have one : P 1 := by intro a; simp
  have dbl (n:ℕ) (hn:0<n) (H:P n) : P (n+n) := by
    intro a
    have H1 := H a
    have H2 := H (fun i=>a (n+i))
    have hh := h ((∑ i∈range n,a i)/(n:ℝ)) ((∑ i∈range n,a (n+i))/(n:ℝ))
    rw [sum_range_add,sum_range_add]
    push_cast
    have hnr : 0<(n:ℝ) := by exact_mod_cast hn
    rw [show ((∑ i∈range n,a i)+(∑ i∈range n,a (n+i)))/((n:ℝ)+n) =
      ((∑ i∈range n,a i)/(n:ℝ)+(∑ i∈range n,a (n+i))/(n:ℝ))/2 by field_simp [hnr.ne',show (n:ℝ)+n≠0 by positivity]; ring_nf; simp]
    apply hh.trans
    apply (le_div_iff₀ (show 0<(n:ℝ)+n by positivity)).mpr
    have H1' := (le_div_iff₀ hnr).mp H1
    have H2' := (le_div_iff₀ hnr).mp H2
    nlinarith
  have down (n:ℕ) (hn:0<n) (H:P (n+1)) : P n := by
    intro a
    let m := (∑ i∈range n,a i)/(n:ℝ)
    let b (i:ℕ) := if i<n then a i else m
    have hb1 : (∑ i∈range n,b i)=∑ i∈range n,a i := by
      exact sum_congr rfl (fun i hi=>if_pos (mem_range.mp hi))
    have hb2 : (∑ i∈range n,g (b i))=∑ i∈range n,g (a i) := by
      apply sum_congr rfl
      intro i hi
      simp [b,mem_range.mp hi]
    have hb3 : b n=m := by simp [b]
    have H' := H b
    rw [sum_range_succ,sum_range_succ,hb1,hb2,hb3] at H'
    have hnr : 0<(n:ℝ) := by exact_mod_cast hn
    have he : (∑ i∈range n,a i)+m=m*((n+1:ℕ):ℝ) := by
      dsimp [m]
      push_cast
      field_simp [hnr.ne'];ring
    rw [he,mul_div_cancel_right₀ _ (by positivity : (((n+1:ℕ):ℝ))≠0)] at H'
    have HH := (le_div_iff₀ (by positivity : 0<((n+1:ℕ):ℝ))).mp H'
    change g m≤_
    apply (le_div_iff₀ hnr).mpr
    push_cast at HH
    nlinarith
  have power (k:ℕ) : P (2^k) := by
    induction k with
    | zero => exact one
    | succ k ih => rw [pow_succ,mul_two];exact dbl _ (by positivity) ih
  have all_down (m:ℕ) : ∀ n,0<n→n≤m→P m→P n := by
    induction m with
    | zero => intro n hn hnm; omega
    | succ m ih =>
      intro n hn hnm H
      rcases eq_or_lt_of_le hnm with eq|lt
      · simpa [eq] using H
      · exact ih n hn (by omega) (down m (by omega) H)
  have H : P (2^n) := power n
  have hle : n≤2^n := (Nat.lt_two_pow_self).le
  exact all_down _ n hn hle H a

theorem solution (f:ℝ→ℝ) (hf:∀ x>0,0<f x)
    (h:∀ x y:ℝ,0<x→0<y→f (Real.sqrt (x*y))≤Real.sqrt (f x*f y))
    (n:ℕ) (hn:0<n) (a:ℕ→ℝ) (ha:∀ i,0<a i) :
    f ((∏ i∈range n,a i)^(1/(n:ℝ))) ≤ (∏ i∈range n,f (a i))^(1/(n:ℝ)) := by
  let g (x:ℝ) := Real.log (f (Real.exp x))
  have hg (x y:ℝ) : g ((x+y)/2)≤(g x+g y)/2 := by
    have H := h (Real.exp x) (Real.exp y) (Real.exp_pos _) (Real.exp_pos _)
    have e : Real.sqrt (Real.exp x*Real.exp y)=Real.exp ((x+y)/2) := by
      rw [←Real.exp_add,Real.sqrt_eq_rpow,←Real.exp_mul]; congr 1;ring
    rw [e] at H
    have L := Real.log_le_log (hf _ (Real.exp_pos _)) H
    rw [Real.log_sqrt (mul_nonneg (hf _ (Real.exp_pos _)).le (hf _ (Real.exp_pos _)).le),Real.log_mul (hf _ (Real.exp_pos _)).ne' (hf _ (Real.exp_pos _)).ne'] at L
    exact L
  have H := finiteJensen g hg n hn (fun i=>Real.log (a i))
  have prodA : 0<∏ i∈range n,a i := prod_pos (fun i _=>ha i)
  have prodF : 0<∏ i∈range n,f (a i) := prod_pos (fun i _=>hf _ (ha i))
  apply (Real.log_le_log_iff (hf _ (Real.rpow_pos_of_pos prodA _)) (Real.rpow_pos_of_pos prodF _)).mp
  rw [Real.log_rpow prodF,Real.log_prod _ _ (fun i _=>(hf _ (ha i)).ne')]
  have e : (∏ i∈range n,a i)^(1/(n:ℝ))=Real.exp ((∑ i∈range n,Real.log (a i))/(n:ℝ)) := by
    rw [Real.rpow_def_of_pos prodA,Real.log_prod _ _ (fun i _=>(ha i).ne')];congr 1;ring
  rw [e]
  change Real.log (f (Real.exp ((∑ i∈range n,Real.log (a i))/(n:ℝ))))≤_
  have hr : (∑ i∈range n,g (Real.log (a i))) = ∑ i∈range n,Real.log (f (a i)) := by
    apply sum_congr rfl
    intro i _
    simp [g,Real.exp_log (ha i)]
  rw [hr] at H
  change g _ ≤ _ 
  convert H using 1; ring
#print axioms solution
end LeanMathProofs.Range0751_0800.N0794
