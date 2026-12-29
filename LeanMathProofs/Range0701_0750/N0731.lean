import Mathlib.Tactic.NormNum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
/-! Lambert–Neufang–Runde, JFA211 (2004)245–269, Definition2.1,
https://citeseerx.ist.psu.edu/document?doi=91e8034c473f7eb012d94edb040904c70aea89d2&repid=rep1&type=pdf#page=6
Real scalar-field operator sequence space over a Banach space, finite index sets
instead of ordered tuples. Three operator-sequence axioms: zero padding, scalar matrix
action bounded by its Euclidean operator norm, and squared norm of a
concatenation bounded by sum of squared norms. Matrix norm bound is
expressed by quantifying over all valid bounds (equivalent in finite dimension).
-/
namespace LeanMathProofs.Range0701_0750.N0731
open scoped BigOperators
noncomputable def euclid {I : Type} [Fintype I] (x : I → ℝ) : ℝ :=
  ‖(WithLp.equiv 2 (I → ℝ)).symm x‖

def act {I J E : Type} [Fintype I] [AddCommMonoid E] [SMul ℝ E]
    (A : J → I → ℝ) (x : I → E) : J → E :=
  fun j => ∑ i, A j i • x i

structure OSS (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] where
  N : ∀ (I : Type) [Fintype I], (I → E) → ℝ
  nonneg : ∀ (I : Type) [Fintype I] (x : I → E), 0 ≤ N I x
  zero : ∀ (I : Type) [Fintype I] (x : I → E), N I x = 0 ↔ x = 0
  triangle : ∀ (I : Type) [Fintype I] (x y : I → E), N I (x+y) ≤ N I x + N I y
  homogeneity : ∀ (I : Type) [Fintype I] (r : ℝ) (x : I → E), N I (r • x) = |r| * N I x
  base : ∀ x : E, N Unit (fun _ => x) = ‖x‖
  matrix : ∀ (I J : Type) [Fintype I] [Fintype J] (A : J → I → ℝ) (c : ℝ),
    0 ≤ c → (∀ x : I → ℝ, euclid (act A x) ≤ c * euclid x) →
    ∀ x : I → E, N J (act A x) ≤ c * N I x
  zeroPad : ∀ (I J : Type) [Fintype I] [Fintype J] (x : I → E),
    N (I ⊕ J) (Sum.elim x (fun _ => 0)) = N I x
  concat : ∀ (I J : Type) [Fintype I] [Fintype J] (x : I → E) (y : J → E),
    N (I ⊕ J) (Sum.elim x y)^2 ≤ N I x ^2 + N J y ^2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem equivalentMatrices (S : OSS E) (I J : Type) [Fintype I] [Fintype J]
    (A : J → I → ℝ) (B : I → J → ℝ)
    (hA : ∀ x : I → ℝ, euclid (act A x) ≤ euclid x)
    (hB : ∀ x : J → ℝ, euclid (act B x) ≤ euclid x)
    (hInv : ∀ x : I → E, act B (act A x) = x) (x : I → E) :
    S.N J (act A x) = S.N I x := by
  have h1 := S.matrix I J A 1 (by norm_num) (by simpa using hA) x
  have h2 := S.matrix J I B 1 (by norm_num) (by simpa using hB) (act A x)
  rw [hInv] at h2
  exact le_antisymm (by simpa using h1) (by simpa using h2)

theorem euclidSq {I : Type} [Fintype I] (x : I → ℝ) :
    euclid x ^2 = ∑ i, ‖x i‖^2 := by
  unfold euclid
  exact PiLp.norm_sq_eq_of_L2 (fun _ : I => ℝ) _

noncomputable def model : OSS ℝ where
  N _ := euclid
  nonneg := fun _ _ x => norm_nonneg _
  zero := by
    intro I _ x
    rw [show euclid x = ‖(WithLp.equiv 2 (I → ℝ)).symm x‖ from rfl,norm_eq_zero]
    constructor
    · intro h
      exact (WithLp.equiv 2 (I → ℝ)).symm.injective (h.trans rfl)
    · rintro rfl
      rfl
  triangle := by
    intro I _ x y
    exact norm_add_le ((WithLp.equiv 2 (I → ℝ)).symm x) ((WithLp.equiv 2 (I → ℝ)).symm y)
  homogeneity := by
    intro I _ r x
    simpa [euclid,Real.norm_eq_abs] using norm_smul r ((WithLp.equiv 2 (I → ℝ)).symm x)
  base := by
    intro x
    apply (sq_eq_sq₀ (show 0 ≤ euclid (fun _ : Unit => x) from norm_nonneg _) (norm_nonneg x)).mp
    rw [euclidSq]
    simp
  matrix := by intros I J _ _ A c hc h x; exact h x
  zeroPad := by
    intro I J _ _ x
    apply (sq_eq_sq₀ (show 0 ≤ euclid (Sum.elim x (fun _ : J => 0)) from norm_nonneg _)
      (show 0 ≤ euclid x from norm_nonneg _)).mp
    rw [euclidSq,euclidSq,Fintype.sum_sum_type]
    simp
  concat := by
    intro I J _ _ x y
    rw [euclidSq,euclidSq,euclidSq,Fintype.sum_sum_type]
    rfl

theorem concrete : model.N (Fin 2) (fun _ => (1 : ℝ)) ^ 2 = 2 := by
  change euclid (fun _ : Fin 2 => (1 : ℝ)) ^ 2 = 2
  rw [euclidSq]
  norm_num
#print axioms equivalentMatrices
#print axioms euclidSq
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0701_0750.N0731
