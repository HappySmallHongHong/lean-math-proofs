import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic
/- DOI 10.7153/mia-2017-20-03, Section 2 Theorems 1–2, pp.32–34.
   The two endpoints can be interchanged, so the proof does not require a<b. -/
namespace LeanMathProofs.Range0401_0450.N0438
open Finset Set
open scoped BigOperators
noncomputable def node (a b : ℝ) (j : ℕ) : ℝ := a + (b-a)/2^j
noncomputable def gap (f : ℝ → ℝ) (a b : ℝ) (j : ℕ) : ℝ :=
    2^(j+1)*((f a+f (node a b j))/2-f (node a b (j+1)))

private theorem extrapolate {f : ℝ→ℝ} (hf : ConvexOn ℝ univ f) (a b v : ℝ)
    (hv : 0≤v ∨ v≤ -1) : (1+v)*f a-v*f b ≤ f ((1+v)*a-v*b) := by
  rcases hv with hv|hv
  · let z := (1+v)*a-v*b
    have hp : 0 < 1+v := by linarith
    have h := hf.2 (mem_univ z) (mem_univ b)
      (show 0≤1/(1+v) by positivity) (show 0≤v/(1+v) by positivity)
      (show 1/(1+v)+v/(1+v)=1 by field_simp)
    simp only [smul_eq_mul] at h
    have harg : 1/(1+v)*z+v/(1+v)*b=a := by dsimp [z]; field_simp [show 1+v ≠ 0 by linarith]
    rw [harg] at h
    have he := (le_div_iff₀ hp).mp (show f a ≤ (f z+v*f b)/(1+v) by convert h using 1; ring)
    dsimp [z] at he
    linarith
  · let z := (1+v)*a-v*b
    have hp : 0 < -v := by linarith
    have h := hf.2 (mem_univ z) (mem_univ a)
      (show 0≤1/(-v) by positivity) (show 0≤(-(1+v))/(-v) by exact div_nonneg (by linarith) hp.le)
      (show 1/(-v)+(-(1+v))/(-v)=1 by field_simp [show v ≠ 0 by linarith])
    simp only [smul_eq_mul] at h
    have harg : 1/(-v)*z+(-(1+v))/(-v)*a=b := by dsimp [z]; field_simp [show v ≠ 0 by linarith]; ring
    rw [harg] at h
    have he := (le_div_iff₀ hp).mp (show f b ≤ (f z-(1+v)*f a)/(-v) by convert h using 1; ring)
    dsimp [z] at he
    linarith

private theorem telescope (f : ℝ→ℝ) (a b v : ℝ) (N : ℕ) :
    (1+v)*f a-v*f b+∑ j ∈ range N, v*gap f a b j =
      (1+2^N*v)*f a-2^N*v*f (node a b N) := by
  induction N with
  | zero => simp [node]
  | succ N ih =>
    rw [sum_range_succ, ← add_assoc, ih]
    unfold gap
    rw [pow_succ]
    ring

theorem solution {f : ℝ→ℝ} (hf : ConvexOn ℝ univ f) (a b v : ℝ)
    (hv : 0≤v ∨ v≤ -1) (N : ℕ) :
    (1+v)*f a-v*f b+∑ j ∈ range N, v*gap f a b j ≤ f ((1+v)*a-v*b) ∧
    (1+v)*f a-v*f b-∑ j ∈ range N, (1+v)*gap f b a j ≤ f ((1+v)*a-v*b) := by
  have h : ∀ a b v : ℝ, 0≤v ∨ v≤ -1 →
      (1+v)*f a-v*f b+∑ j ∈ range N, v*gap f a b j ≤ f ((1+v)*a-v*b) := by
    intro a b v hv
    rw [telescope]
    have hv' : 0≤(2:ℝ)^N*v ∨ (2:ℝ)^N*v≤ -1 := by
      rcases hv with hv|hv
      · exact Or.inl (by positivity)
      · have hp : 1≤(2:ℝ)^N := one_le_pow₀ (by norm_num)
        exact Or.inr (by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp) (show v≤0 by linarith)])
    have he := extrapolate hf a (node a b N) (2^N*v) hv'
    have harg : (1+2^N*v)*a-2^N*v*node a b N=(1+v)*a-v*b := by
      unfold node
      field_simp
      ring
    rwa [harg] at he
  refine ⟨h a b v hv, ?_⟩
  have hv' : 0≤-1-v ∨ -1-v≤ -1 := by rcases hv with hv|hv <;> [right; left] <;> linarith
  have h' := h b a (-1-v) hv'
  have harg : (1+(-1-v))*b-(-1-v)*a=(1+v)*a-v*b := by ring
  rw [harg] at h'
  have he : (∑ j ∈ range N, (-1-v)*gap f b a j) =
      -(∑ j ∈ range N, (1+v)*gap f b a j) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [he] at h'
  linarith
#print axioms solution
end LeanMathProofs.Range0401_0450.N0438
