import Mathlib.Tactic
/- G. Bennett, JMI 1(4) (2007), Proposition6 Eq(70) p462,
   https://files.ele-math.com/articles/jmi-01-39.pdf#page=14.
   One-indexed source sequence represented with index starting at zero. -/
namespace LeanMathProofs.Range0601_0650.N0625
open Finset
open scoped BigOperators
theorem solution (a : ℕ→ℝ) (ha : ∀ n,0<a n) (_hm : Monotone a)
    (h : Monotone (fun n : ℕ => ((n+1:ℕ):ℝ)*(a (n+1)/a n-1))) :
    Monotone (fun n : ℕ => ((n+1:ℕ):ℝ)*a (n+1)/(∑ i∈range (n+1),a i)) := by
  let d (i : ℕ) := ((i+1:ℕ):ℝ)*a (i+1)-(i:ℝ)*a i
  let D (n : ℕ) := ∑ i∈range (n+1),a i
  let N (n : ℕ) := ∑ i∈range (n+1),d i
  have hpos (n : ℕ) : 0<D n := by
    unfold D
    exact sum_pos (fun i _=>ha i) (nonempty_range_iff.mpr (by omega))
  have hN (n : ℕ) : N n=((n+1:ℕ):ℝ)*a (n+1) := by
    induction n with
    | zero => simp [N,d]
    | succ n ih =>
      change (∑ i∈range (n+1+1),d i)=_
      rw [sum_range_succ]
      change N n+d (n+1)=_
      rw [ih]
      unfold d
      push_cast
      ring
  have hratio (i : ℕ) : d i/a i=((i+1:ℕ):ℝ)*(a (i+1)/a i-1)+1 := by
    unfold d
    push_cast
    field_simp [(ha i).ne']; ring
  have hd : Monotone (fun i=>d i/a i) := by
    intro i j hij
    change d i/a i≤d j/a j
    rw [hratio,hratio]
    exact add_le_add_right (h hij) _
  have H (n : ℕ) : N n/D n≤d (n+1)/a (n+1) := by
    have hh (i : ℕ) (hi : i∈range (n+1)) : d i≤a i*(d (n+1)/a (n+1)) := by
      have h' := hd (show i≤n+1 from (mem_range.mp hi).le)
      have H := (div_le_iff₀ (ha i)).mp h'
      linarith
    have H := sum_le_sum hh
    rw [←sum_mul] at H
    apply (div_le_iff₀ (hpos n)).mpr
    unfold N D
    linarith
  apply monotone_nat_of_le_succ
  intro n
  rw [←hN n,←hN (n+1)]
  change N n/D n≤N (n+1)/D (n+1)
  have hD : D (n+1)=D n+a (n+1) := by unfold D; exact sum_range_succ _ _
  have hNs : N (n+1)=N n+d (n+1) := by unfold N; exact sum_range_succ _ _
  have hineq := (div_le_div_iff₀ (hpos n) (ha (n+1))).mp (H n)
  apply (div_le_div_iff₀ (hpos n) (hpos (n+1))).mpr
  rw [hD,hNs]
  nlinarith
#print axioms solution
end LeanMathProofs.Range0601_0650.N0625
