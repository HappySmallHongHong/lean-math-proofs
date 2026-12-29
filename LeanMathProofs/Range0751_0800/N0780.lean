import Mathlib.Tactic
/- A. R. Goswami and Zs. Páles, JMI 17 (2023), Proposition 4.3,
   Eq.(24), p.470, https://files.ele-math.com/articles/jmi-17-31.pdf#page=12.
   For domain [0,L), Γ property, u₀≥0 and u_i>0 for i>0,
   the weighted prefix-sum upper bound follows. -/
namespace LeanMathProofs.Range0751_0800.N0780
open Finset
open scoped BigOperators
def Gamma (f:ℝ→ℝ) (L:ℝ) : Prop :=
  ∀ x y:ℝ,0≤x → 0<y → x+y<L →f (x+y)≤f x+(2*x+y)/y*f y
theorem solution (f:ℝ→ℝ) (L:ℝ) (hf:Gamma f L) (u:ℕ→ℝ) (n:ℕ)
    (hu:0≤u 0) (hp:∀ i : ℕ, 0 < i → i ≤ n → 0 < u i) (hs:(∑ i∈range (n+1),u i)<L) :
    f (∑ i∈range (n+1),u i) ≤ f (u 0) +
      ∑ i∈range n, (2*(∑ j∈range (i+1),u j)+u (i+1))/u (i+1)*f (u (i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos := hp (n+1) (by omega) (by omega)
    have hsum : 0≤∑ i∈range (n+1),u i := by
      apply sum_nonneg
      intro i hi
      by_cases h:i=0
      · simpa [h] using hu
      · exact (hp i (by omega) (by have H:=mem_range.mp hi; omega)).le
    have hprev : ∑ i∈range (n+1),u i<L := by rw [sum_range_succ] at hs; linarith
    have H := hf _ _ hsum hpos (by simpa [sum_range_succ] using hs)
    rw [sum_range_succ (f:=u),sum_range_succ (f:=fun i => (2*(∑ j∈range (i+1),u j)+u (i+1))/u (i+1)*f (u (i+1)))]
    have hi := ih (fun i hi hni=>hp i hi (by omega)) hprev
    linarith
#print axioms solution
end LeanMathProofs.Range0751_0800.N0780
