import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic
/- G. J. O. Jameson, MIA 23 (2020), Theorem 1 pp.1471–72,
   https://files.ele-math.com/articles/mia-23-105.pdf#page=3.
   Source sequences start at one. Both monotonic directions are represented
   by a sign parameter ε=1 or −1. -/
namespace LeanMathProofs.Range0701_0750.N0729
open Finset Set
open scoped BigOperators
noncomputable def C (a:ℕ→ℝ) (n:ℕ) := (∑ i∈range (n+1),a i)/((n+1:ℕ):ℝ)
theorem solution (a : ℕ→ℝ) (ha : ∀ n,0<a n)
    (hmean : ∀ f : ℝ→ℝ, ConvexOn ℝ (Ici 0) f →
      Monotone (fun n=> (∑ i∈range (n+1),f (a i/C a n))/((n+1:ℕ):ℝ))) :
    (Monotone a → Monotone (fun n=>a (n+1)/C a n)) ∧
    (Antitone a → Antitone (fun n=>a (n+1)/C a n)) := by
  have hC (n:ℕ) : 0<C a n := by
    unfold C
    exact div_pos (sum_pos (fun i _=>ha i) ⟨0,mem_range.mpr (by omega)⟩) (by positivity)
  have general (ε:ℝ) (_hε : ε=1 ∨ ε= -1) (hm : Monotone (fun i=>ε*a i)) (n:ℕ) :
      ε*(a (n+1)/C a n) ≤ ε*(a (n+2)/C a (n+1)) := by
    let b := a (n+1)/C a (n+2)
    let f (t:ℝ) := max (ε*(t-b)) 0
    have hf : ConvexOn ℝ (Ici 0) f := by
      refine ⟨convex_Ici _,?_⟩
      intro x _ y _ u v hu hv huv
      simp only [smul_eq_mul,f]
      apply max_le
      · have h1 := mul_le_mul_of_nonneg_left (le_max_left (ε*(x-b)) 0) hu
        have h2 := mul_le_mul_of_nonneg_left (le_max_left (ε*(y-b)) 0) hv
        have e : ε*(u*x+v*y-b)=u*(ε*(x-b))+v*(ε*(y-b)) := by
          calc
            _ = ε*(u*x+v*y-(u+v)*b) := by rw [huv,one_mul]
            _ = _ := by ring
        linarith
      · positivity
    have hzero (i:ℕ) (hi : i<n+2) : f (a i/C a (n+2))=0 := by
      have H := hm (show i≤n+1 by omega)
      change ε*a i≤ε*a (n+1) at H
      have h := div_le_div_of_nonneg_right H (hC (n+2)).le
      apply max_eq_right
      dsimp [b]
      rw [mul_sub]
      rw [←mul_div_assoc,←mul_div_assoc]
      linarith
    have hlast : f (a (n+2)/C a (n+2))= ε*(a (n+2)/C a (n+2)-b) := by
      apply max_eq_left
      have H := hm (show n+1≤n+2 by omega)
      change ε*a (n+1)≤ε*a (n+2) at H
      have H' := div_le_div_of_nonneg_right H (hC (n+2)).le
      dsimp [b]
      rw [mul_sub,←mul_div_assoc,←mul_div_assoc]
      linarith
    have hsum : (∑ i∈range (n+3),f (a i/C a (n+2)))=ε*(a (n+2)/C a (n+2)-b) := by
      rw [show n+3=n+2+1 by omega,sum_range_succ,hlast]
      have H : (∑ i∈range (n+2),f (a i/C a (n+2)))=0 := sum_eq_zero (fun i hi=>hzero i (mem_range.mp hi))
      rw [H,zero_add]
    have H := hmean f hf (Nat.le_succ (n+1))
    change (∑ i∈range (n+2),f (a i/C a (n+1)))/((n+2:ℕ):ℝ) ≤ (∑ i∈range (n+3),f (a i/C a (n+2)))/((n+3:ℕ):ℝ) at H
    rw [hsum] at H
    have hpiece : ε*(a (n+1)/C a (n+1)-b) ≤ ∑ i∈range (n+2),f (a i/C a (n+1)) :=
      (le_max_left _ 0).trans (single_le_sum (f:=fun i=>f (a i/C a (n+1))) (fun i _=>le_max_right _ _) (mem_range.mpr (by omega : n+1<n+2)))
    have H' := (div_le_div_iff₀ (show 0<((n+2:ℕ):ℝ) by positivity) (show 0<((n+3:ℕ):ℝ) by positivity)).mp
      ((div_le_div_of_nonneg_right hpiece (by positivity)).trans H)
    let A := ∑ i∈range (n+1),a i
    let B := ∑ i∈range (n+2),a i
    let E := ∑ i∈range (n+3),a i
    have hA : 0<A := sum_pos (fun i _=>ha i) ⟨0,mem_range.mpr (by omega)⟩
    have hB : 0<B := sum_pos (fun i _=>ha i) ⟨0,mem_range.mpr (by omega)⟩
    have hE : 0<E := sum_pos (fun i _=>ha i) ⟨0,mem_range.mpr (by omega)⟩
    have eB : B=A+a (n+1) := sum_range_succ _ _
    have eE : E=B+a (n+2) := sum_range_succ _ _
    dsimp [b] at H'
    change ε*(a (n+1)/(B/((n+2:ℕ):ℝ))-a (n+1)/(E/((n+3:ℕ):ℝ)))*((n+3:ℕ):ℝ) ≤
      ε*(a (n+2)/(E/((n+3:ℕ):ℝ))-a (n+1)/(E/((n+3:ℕ):ℝ)))*((n+2:ℕ):ℝ) at H'
    change ε*(a (n+1)/(A/((n+1:ℕ):ℝ)))≤ε*(a (n+2)/(B/((n+2:ℕ):ℝ)))
    rw [div_div_eq_mul_div,div_div_eq_mul_div] at H' ⊢
    simp only [div_div_eq_mul_div] at H'
    have H'' := mul_le_mul_of_nonneg_right H' (show 0≤B*E by positivity)
    -- Clear positive factors directly from the original inequality.
    have Hraw : ε*a (n+1)*((n+2:ℕ):ℝ)*E*(((n+3:ℕ):ℝ)) -
          ε*a (n+1)*((n+3:ℕ):ℝ)^2*B
        ≤ ε*(a (n+2)-a (n+1))*((n+3:ℕ):ℝ)*((n+2:ℕ):ℝ)*B := by
      convert H'' using 1 <;> field_simp [hB.ne',hE.ne'] <;> ring
    have Hred : ε*a (n+1)*((n+2:ℕ):ℝ)*E-ε*a (n+1)*((n+3:ℕ):ℝ)*B ≤
        ε*(a (n+2)-a (n+1))*((n+2:ℕ):ℝ)*B := by
      apply (mul_le_mul_right (show 0<((n+3:ℕ):ℝ) by positivity)).mp
      convert Hraw using 1 <;> ring
    rw [←mul_div_assoc,←mul_div_assoc]
    apply (div_le_div_iff₀ hA hB).mpr
    rw [eE,eB] at Hred
    rw [eB]
    push_cast at *
    nlinarith
  constructor
  · intro hm
    apply monotone_nat_of_le_succ
    intro n
    simpa using general 1 (Or.inl rfl) (by simpa using hm) n
  · intro hm
    apply antitone_nat_of_succ_le
    intro n
    have H := general (-1) (Or.inr rfl) (fun i j hij=>by simpa using hm hij) n
    linarith
#print axioms solution
end LeanMathProofs.Range0701_0750.N0729
