import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Khojasteh–Shukla–Radenović, A New Approach to the Study of Fixed Point
Theory for Simulation Functions, Filomat 29(6) (2015) 1189–1194,
Definition 2.1: https://www.pmf.ni.ac.rs/filomat-content/2015/29%20-%206/29-6-04%20-%20498.pdf
Simulation function on nonnegative real pairs. The sequential negative
limsup condition is written as eventual uniform negative gap; this is
equivalent to a strictly negative extended-real limsup.
-/
namespace LeanMathProofs.Range0701_0750.N0737
def converges (a : ℕ → ℝ) (l : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |a n-l| < ε
structure Simulation where
  z : ℝ → ℝ → ℝ
  origin : z 0 0 = 0
  strict : ∀ t s, 0 < t → 0 < s → z t s < s-t
  negativeLimit : ∀ (t s : ℕ → ℝ) (l : ℝ), 0 < l →
    (∀ n, 0 < t n) → (∀ n, 0 < s n) →
    converges t l → converges s l →
    ∃ ε > 0, ∃ N : ℕ, ∀ n ≥ N, z (t n) (s n) ≤ -ε

theorem decreases (Z : Simulation) (t s : ℝ) (ht : 0 < t) (hs : 0 < s)
    (h : 0 ≤ Z.z t s) : t < s := by linarith [Z.strict t s ht hs]

theorem positiveCommonLimitImpossible (Z : Simulation) (t s : ℕ → ℝ) (l : ℝ)
    (ht : ∀ n, 0 < t n) (hs : ∀ n, 0 < s n)
    (h1 : converges t l) (h2 : converges s l) (hz : ∀ n, 0 ≤ Z.z (t n) (s n)) : l ≤ 0 := by
  by_contra! hl
  obtain ⟨ε,he,N,hN⟩ := Z.negativeLimit t s l hl ht hs h1 h2
  linarith [hN N le_rfl,hz N]

theorem uniqueFixed {X : Type*} (Z : Simulation) (d : X → X → ℝ) (T : X → X)
    (hd : ∀ x y, x ≠ y → 0 < d x y)
    (hZ : ∀ x y, 0 ≤ Z.z (d (T x) (T y)) (d x y))
    (x y : X) (hx : T x = x) (hy : T y = y) : x = y := by
  by_contra hn
  have h := hZ x y
  rw [hx,hy] at h
  exact lt_irrefl _ (decreases Z _ _ (hd _ _ hn) (hd _ _ hn) h)

noncomputable def model : Simulation where
  z t s := s/2-t
  origin := by ring
  strict := by intro t s ht hs; linarith
  negativeLimit := by
    intro t s l hl ht hs h1 h2
    obtain ⟨N,hN⟩ := h1 (l/8) (by linarith)
    obtain ⟨M,hM⟩ := h2 (l/8) (by linarith)
    refine ⟨l/4,by linarith,max N M,?_⟩
    intro n hn
    have htn := abs_lt.mp (hN n (le_trans (le_max_left _ _) hn))
    have hsn := abs_lt.mp (hM n (le_trans (le_max_right _ _) hn))
    linarith [htn.1,hsn.2]

theorem concrete : model.z 1 3 > 0 ∧ model.z 2 3 < 0 := by
  unfold model
  constructor <;> norm_num
#print axioms decreases
#print axioms positiveCommonLimitImpossible
#print axioms uniqueFixed
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0701_0750.N0737
