import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
open scoped BigOperators
namespace LeanMathProofs.Range1251_1300.N1275
variable {X : Type*} [PseudoMetricSpace X]
/-- Chain length controls endpoint color distance, independent of the color space. -/
theorem chain (p : ℕ → X) (n : ℕ) (δ : ℝ)
    (h : ∀ k<n,dist (p k) (p (k+1))≤δ) :
    dist (p 0) (p n) ≤ (n:ℝ)*δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ dist (p 0) (p n) + dist (p n) (p (n+1)) := dist_triangle _ _ _
      _ ≤ (n:ℝ)*δ+δ := add_le_add (ih fun k hk => h k (by omega)) (h n (by omega))
      _ = _ := by push_cast; ring
/-- Mathematics 14 (2026), 4000, Proposition 2, diameter and variance inequalities.
Finite component cardinality is n; graph diameter ℓ provides bounded chain
witnesses. Color space has diameter at most one on the sampled points. -/
theorem component_bounds {n : ℕ} (hn : 0<n) (f : Fin n→X) (ℓ : ℕ) (δ : ℝ)
    (hd : 0≤δ) (hcolor : ∀ i j,dist (f i) (f j)≤1)
    (hpath : ∀ i j, ∃ p : ℕ→X, ∃ k≤ℓ,
      p 0=f i ∧ p k=f j ∧ ∀ t<k,dist (p t) (p (t+1))≤δ) :
    (∀ i j,dist (f i) (f j)≤min 1 ((ℓ:ℝ)*δ)) ∧
    ((∑ i, ∑ j, dist (f i) (f j)^2)/(n:ℝ)^2 ≤
      (1-1/(n:ℝ))*min 1 ((ℓ:ℝ)^2*δ^2)) := by
  have hb (i j : Fin n) : dist (f i) (f j)≤min 1 ((ℓ:ℝ)*δ) := by
    obtain ⟨p,k,hk,h0,hend,hsteps⟩ := hpath i j
    have hh := chain p k δ hsteps
    rw [h0,hend] at hh
    exact le_min (hcolor i j) (hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hd))
  refine ⟨hb,?_⟩
  let B := min 1 ((ℓ:ℝ)^2*δ^2)
  have hB : 0≤B := le_min (by norm_num) (by positivity)
  have hp (i j : Fin n) : dist (f i) (f j)^2 ≤ B := by
    have h := hb i j
    have h0 := (le_min_iff.mp h).1
    have h1 := (le_min_iff.mp h).2
    apply le_min
    · nlinarith [mul_nonneg (sub_nonneg.mpr h0) (add_nonneg (by norm_num : (0:ℝ)≤1) (dist_nonneg : 0≤dist (f i) (f j)))]
    · rw [←mul_pow]
      exact (sq_le_sq₀ dist_nonneg (by positivity)).2 h1
  have hs (i : Fin n) : (∑ j,dist (f i) (f j)^2)≤(n-1:ℕ)*B := by
    classical
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [dist_self,zero_pow (by decide : 2 ≠ 0),add_zero]
    calc
      _ ≤ ∑ j ∈ (Finset.univ.erase i), B := Finset.sum_le_sum fun j _ => hp i j
      _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ i),nsmul_eq_mul]
  have ht : (∑ i,∑ j,dist (f i) (f j)^2) ≤ (n:ℝ)*((n-1:ℕ)*B) := by
    calc
      _ ≤ ∑ _i : Fin n, (n-1:ℕ)*B := Finset.sum_le_sum fun i _ => hs i
      _ = _ := by simp [nsmul_eq_mul]
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  change (∑ i,∑ j,dist (f i) (f j)^2)/(n:ℝ)^2 ≤ (1-1/(n:ℝ))*B
  apply (div_le_iff₀ (by positivity : 0<(n:ℝ)^2)).2
  calc
    _ ≤ _ := ht
    _ = _ := by rw [Nat.cast_sub (by omega : 1≤n)]; push_cast; field_simp; ring
#print axioms component_bounds
end LeanMathProofs.Range1251_1300.N1275
