import Mathlib.Tactic
/- Bautista-Ramos, Guillén-Galván, Gómez-Salgado, JMI 19 (2025),
   Theorem 1, equation (11), p.465, https://files.ele-math.com/articles/jmi-19-29.pdf#page=5.
   Ultra log-concavity implies the two-index weighted inequality. -/
namespace LeanMathProofs.Range0801_0850.N0807
theorem solution (a:ℕ → ℝ) (A:ℝ) (k l:ℕ) (hk:1 ≤ k) (hkl:k ≤ l) (hA:(l:ℝ) < A)
    (ha:∀ i,0 ≤ a i)
    (hhole:∀ i j m:ℕ,i ≤ j → j ≤ m → 0 < a i → 0 < a m → 0 < a j)
    (hlocal : ∀ (i : ℕ), (1  ≤  i) → ((i : ℝ)  <  A) → 
      (A-(i:ℝ))/(i+1:ℝ)*(a i)^2  ≥  (A-(i:ℝ)+1)/(i:ℝ)*a (i-1)*a (i+1)) :
    a k*a l  ≥  ((l+1:ℝ)*(A-(k:ℝ)+1))/((k:ℝ)*(A-(l:ℝ)))*a (k-1)*a (l+1) := by
  by_cases h0:a (k-1)=0 ∨ a (l+1)=0
  · rcases h0 with h|h <;>  rw [h] <;>  simp <;>  exact mul_nonneg (ha k) (ha l)
  push_neg at h0
  have hp : ∀ (i : ℕ), (k-1  ≤  i) → (i  ≤  l+1) → 0  <  a i := fun i hi hj=>hhole (k-1) i (l+1) hi hj (lt_of_le_of_ne (ha _) (Ne.symm h0.1)) (lt_of_le_of_ne (ha _) (Ne.symm h0.2))
  let R (i:ℕ) := ((i:ℝ)*a i)/((A-(i:ℝ)+1)*a (i-1))
  have step : ∀ (i : ℕ), (k  ≤  i) → (i  ≤  l) → R (i+1) ≤ R i := by
    intro i hi hj
    have hia : (i:ℝ)  <  A := lt_of_le_of_lt (by exact_mod_cast hj) hA
    have hi0 : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
    have hia0 : 0 < A-(i:ℝ) := sub_pos.mpr hia
    have hi1 : 0 < (i+1:ℝ) := by positivity
    have hpi := hp i (by omega) (by omega)
    have hpm := hp (i-1) (by omega) (by omega)
    have H:=hlocal i (by omega) hia
    have HH:=mul_le_mul_of_nonneg_right H (show 0 ≤ (i:ℝ)*(i+1:ℝ) by positivity)
    have E1 : ((A-(i:ℝ))/(i+1:ℝ)*(a i)^2)*((i:ℝ)*(i+1:ℝ))=(A-(i:ℝ))*(a i)^2*(i:ℝ) := by field_simp;ring
    have E2 : ((A-(i:ℝ)+1)/(i:ℝ)*a (i-1)*a (i+1))*((i:ℝ)*(i+1:ℝ))=(A-(i:ℝ)+1)*a (i-1)*a (i+1)*(i+1:ℝ) := by field_simp;ring
    rw [E1,E2] at HH
    dsimp [R]
    rw [Nat.cast_add,Nat.cast_one]
    apply (div_le_div_iff₀ (mul_pos (by linarith : 0 < A-((i:ℝ)+1)+1) hpi) (mul_pos (by linarith : 0 < A-(i:ℝ)+1) hpm)).mpr
    nlinarith only [HH]
  have chain : ∀ (d : ℕ), (k+d  ≤  l+1) → R (k+d)  ≤  R k := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      intro hd
      have H := step (k+d) (by omega) (by omega)
      have I := ih (by omega)
      exact H.trans I
  have H : R (l+1) ≤ R k := by simpa [show k+(l+1-k)=l+1 by omega] using chain (l+1-k) (by omega)
  dsimp [R] at H
  rw [Nat.cast_add,Nat.cast_one] at H
  have hpos : 0 < (A-((l:ℝ)+1)+1)*a l := by
    have := hp l (by omega) (by omega)
    exact mul_pos (by linarith) this
  have hpos2 : 0 < (A-(k:ℝ)+1)*a (k-1) := by
    have : (k:ℝ) ≤ l := by exact_mod_cast hkl
    have : 0 < a (k-1) := hp _ (by omega) (by omega)
    exact mul_pos (by linarith) this
  have H' := (div_le_div_iff₀ hpos hpos2).mp H
  have hkpos : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hd : 0 < (k:ℝ)*(A-(l:ℝ)) := mul_pos hkpos (sub_pos.mpr hA)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (div_le_iff₀ hd).mpr
  nlinarith only [H']
#print axioms solution
end LeanMathProofs.Range0801_0850.N0807
