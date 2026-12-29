import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Real.Lemmas
/-! Shorrocks, The Measurement of Mobility, Econometrica 46 (1978), §2,
axioms N, I/SI, M, PM:
https://perso.amse-aixmarseille.fr/lubrano/Amidex/Biblio/Shorrocks%20Measuring%20mobility%20Ect%201978.pdf#page=4
A two-class transition matrix has off-diagonal rates a,b and diagonal
entries 1-a,1-b. We separately study the compatible normalization,
strong immobility and strict mobility monotonicity subsystem (with
continuity). The author expressly notes the incompatibility of PM,
normalization, and strict monotonicity: this is not a new source error.
-/
namespace LeanMathProofs.Range0851_0900.N0856
def valid (a b : ℝ) : Prop := 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1

structure Index where
  score : ℝ → ℝ → ℝ
  continuous : Continuous (Function.uncurry score)
  normalized : ∀ a b, valid a b → 0 ≤ score a b ∧ score a b ≤ 1
  strongImmobility : ∀ a b, valid a b → (score a b = 0 ↔ a = 0 ∧ b = 0)
  monotone : ∀ a b c d, valid a b → valid c d → a ≤ c → b ≤ d →
    (a < c ∨ b < d) → score a b < score c d

def perfectMobility (I : Index) : Prop :=
  ∀ a b, valid a b → a+b=1 → I.score a b=1

theorem noPerfect (I : Index) : ¬ perfectMobility I := by
  intro h
  have hv : valid (1/2) (1/2) := by unfold valid; norm_num
  have hv' : valid 1 1 := by unfold valid; norm_num
  have H := h _ _ hv (by norm_num)
  have ht := I.monotone _ _ _ _ hv hv' (by norm_num) (by norm_num) (Or.inl (by norm_num))
  rw [H] at ht
  exact (not_lt_of_ge (I.normalized _ _ hv').2) ht

theorem strictPositive (I : Index) (a b : ℝ) (h : valid a b) (hne : a ≠ 0 ∨ b ≠ 0) :
    0 < I.score a b := by
  have H := I.strongImmobility a b h
  apply lt_of_le_of_ne (I.normalized a b h).1
  intro hh
  exact hne.elim (fun h => h (H.mp hh.symm).1) (fun h => h (H.mp hh.symm).2)

noncomputable def model : Index where
  score a b := (a+b)/2
  continuous := (continuous_fst.add continuous_snd).div_const 2
  normalized := by intro a b h; exact ⟨by linarith [h.1,h.2.2.1],by linarith [h.2.1,h.2.2.2]⟩
  strongImmobility := by
    intro a b h
    constructor
    · intro e; exact ⟨by linarith [h.1,h.2.2.1],by linarith [h.1,h.2.2.1]⟩
    · rintro ⟨rfl,rfl⟩; norm_num
  monotone := by
    intro a b c d _ _ hac hbd hs
    rcases hs with h|h <;> linarith

theorem concrete : model.score 1 1 = 1 ∧ model.score (1/2) (1/2) = 1/2 := by norm_num [model]

#print axioms noPerfect
#print axioms strictPositive
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0851_0900.N0856
