import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! Dorin Mărghidanu, On some means that refine AM–PM inequality (2024),
Romanian Mathematical Magazine, Theorem 7, eq. (15).
https://www.ssmrmh.ro/wp-content/uploads/2024/06/ON-SOME-MEANS-THAT-REFINE-AM-PM-INEQUALITY.pdf#page=3
-/
namespace LeanMathProofs.Range0151_0200.N0185
open scoped BigOperators
noncomputable section
private theorem shift {n : ℕ} [NeZero n] (v : Fin n → ℝ) (j : Fin n) :
    ∑ i, v (i+j) = ∑ i, v i := by
  exact Equiv.sum_comp (Equiv.addRight j) v

theorem solution (n m : ℕ) [NeZero n] (hm : 2≤m)
    (a p : Fin n → ℝ) (ha : ∀ i, 0≤a i) (hp : ∀ i, 0≤p i) (hp1 : ∑ i, p i = 1) :
    (∑ i, a i)/(n:ℝ) ≤ (∑ i, (∑ j, p j*(a (i+j))^m)^(1/(m:ℝ)))/(n:ℝ) ∧
      (∑ i, (∑ j, p j*(a (i+j))^m)^(1/(m:ℝ)))/(n:ℝ) ≤
      ((∑ i, (a i)^m)/(n:ℝ))^(1/(m:ℝ)) := by
  have hm0 : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hm1 : 1≤(m:ℝ) := by exact_mod_cast (show 1≤m by omega)
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne n))
  let R : Fin n → ℝ := fun i => ∑ j, p j*(a (i+j))^m
  have hR : ∀ i, 0≤R i := by
    intro i
    dsimp [R]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (pow_nonneg (ha _) _)
  have hr : 0≤1/(m:ℝ) := by positivity
  have hr1 : 1/(m:ℝ)≤1 := (div_le_iff₀ hm0).2 (by linarith)
  have hf := Real.concaveOn_rpow hr hr1
  have rootpow (u : ℝ) (hu : 0≤u) : (u^m)^(1/(m:ℝ))=u := by
    rw [← Real.rpow_natCast_mul hu]
    have he : (m:ℝ)*(1/(m:ℝ))=1 := by field_simp [hm0.ne']
    rw [he,Real.rpow_one]
  have localGap (i : Fin n) : (∑ j, p j*a (i+j)) ≤ (R i)^(1/(m:ℝ)) := by
    have hmem : ∀ j ∈ (Finset.univ : Finset (Fin n)), (a (i+j))^m ∈ Set.Ici (0:ℝ) :=
      fun j _ => pow_nonneg (ha _) _
    have h := hf.le_map_sum (t := (Finset.univ : Finset (Fin n))) (w := p) (p := fun j => (a (i+j))^m)
      (fun j _ => hp j) hp1 hmem
    simp only [smul_eq_mul] at h
    simp_rw [rootpow _ (ha _)] at h
    exact h
  have sum_shift (v : Fin n → ℝ) : (∑ i, ∑ j, p j*v (i+j))=∑ i, v i := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,shift]
    rw [← Finset.sum_mul,hp1,one_mul]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => localGap i)
  rw [sum_shift] at hsum
  constructor
  · exact div_le_div_of_nonneg_right hsum hn0.le
  · have hW : ∑ i : Fin n, (1/(n:ℝ)) = 1 := by
      simp [hn0.ne']
    have hmem : ∀ i ∈ (Finset.univ : Finset (Fin n)), R i ∈ Set.Ici (0:ℝ) := fun i _ => hR i
    have h := hf.le_map_sum (t := (Finset.univ : Finset (Fin n))) (w := fun _ => 1/(n:ℝ))
      (p := R) (fun _ _ => by positivity) hW hmem
    simp only [smul_eq_mul] at h
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h
    have hS : (∑ i, R i)=∑ i, (a i)^m := sum_shift (fun j => (a j)^m)
    rw [hS] at h
    simpa [R,one_div,div_eq_mul_inv,mul_comm] using h
#print axioms solution
end
end LeanMathProofs.Range0151_0200.N0185
