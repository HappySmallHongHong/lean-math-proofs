import Mathlib.Tactic
/-! Andy Liu, Mathematics Competitions 30(1) (2017), Spring 2017 P3 p60,
https://www.wfnmc.org/Journal%202017%201.pdf#page=65 .
Part (a) possible, part (b) impossible. Finite positive collections.
-/
namespace LeanMathProofs.Range1051_1100.N1091
open Finset
def a {ι : Type*} (s : Finset ι) (x : ι→ℝ) (k:ℕ) := ∑ i ∈ s, x i^k

theorem difference_mono {ι : Type*} (s:Finset ι) (x:ι→ℝ) (hx:∀ i∈s,0≤x i) (k:ℕ) :
    a s x (k+1)-a s x k ≤ a s x (k+2)-a s x (k+1) := by
  unfold a
  have h := Finset.sum_nonneg (s:=s) (f:=fun i=>x i^k*(x i-1)^2)
    (fun i hi=>mul_nonneg (pow_nonneg (hx i hi) _) (sq_nonneg _))
  have hsum : ∑ i∈s, x i^k*(x i-1)^2 =
      (∑ i∈s, x i^(k+2)) - 2*(∑ i∈s, x i^(k+1))+(∑ i∈s, x i^k) := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [pow_succ' _ (k+1),pow_succ' _ k]
    ring
  rw [hsum] at h
  linarith

theorem impossible {ι : Type*} (s:Finset ι) (x:ι→ℝ)
    (hx:∀ i∈s,0≤x i) :
    ¬ (a s x 4<a s x 5 ∧ a s x 6<a s x 5) := by
  rintro ⟨h1,h2⟩
  have h:=difference_mono s x hx 4
  norm_num at h
  linarith

noncomputable def x : Fin 2 → ℝ := ![1/2,65/64]
noncomputable def b (k:ℕ) := a (univ : Finset (Fin 2)) x k
theorem turn : b 1>b 2 ∧ b 2>b 3 ∧ b 3>b 4 ∧ b 4>b 5 ∧ b 5<b 6 := by
  norm_num [b,a,x,Fin.sum_univ_two]

theorem rises (k:ℕ) : b (5+k)<b (5+k+1) := by
  induction k with
  | zero => exact turn.2.2.2.2
  | succ k ih =>
    have h := difference_mono (univ : Finset (Fin 2)) x
      (by intro i _; fin_cases i <;> norm_num [x]) (5+k)
    change b (5+k+1)-b (5+k)≤b (5+k+2)-b (5+k+1) at h
    rw [show 5+(k+1)=5+k+1 by omega]
    linarith

theorem possible : (∀ i : Fin 2, 0<x i) ∧
    b 1>b 2 ∧ b 2>b 3 ∧ b 3>b 4 ∧ b 4>b 5 ∧ ∀ k:ℕ,b (5+k)<b (5+k+1) := by
  exact ⟨by intro i; fin_cases i <;> norm_num [x],turn.1,turn.2.1,turn.2.2.1,turn.2.2.2.1,rises⟩
#print axioms difference_mono
#print axioms impossible
#print axioms turn
#print axioms rises
#print axioms possible
end LeanMathProofs.Range1051_1100.N1091
