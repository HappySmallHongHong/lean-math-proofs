import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/-! Bosmans and Öztürk, An axiomatic approach to the measurement of envy,
DOI 10.1007/s00355-017-1082-4, Proposition 2.
Numerical ratio representation of elementary envy on positive ray utilities,
restricted to cases with positive envy and strictly increasing transform. -/
noncomputable section
namespace LeanMathProofs.Range0951_1000.N0986
structure Measure where
  phi : ℝ → ℝ
  increasing : StrictMono phi
  zero : phi 1=0

def envy (M : Measure) (own other : ℝ) := max 0 (M.phi (other/own))
theorem comparison (M : Measure) {a b c d : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hab : a < b) (hcd : c < d) :
    envy M a b ≤ envy M c d ↔ b*c ≤ d*a := by
  have h1 : 1 < b/a := (lt_div_iff₀ ha).2 (by linarith)
  have h2 : 1 < d/c := (lt_div_iff₀ hc).2 (by linarith)
  have p1 : 0 < M.phi (b/a) := by rw [←M.zero]; exact M.increasing h1
  have p2 : 0 < M.phi (d/c) := by rw [←M.zero]; exact M.increasing h2
  unfold envy
  rw [max_eq_right p1.le,max_eq_right p2.le, M.increasing.le_iff_le]
  rw [div_le_div_iff₀ ha hc]

def model : Measure := ⟨fun x => x-1, by intro a b h; dsimp; linarith, by norm_num⟩
theorem modelExample : envy model 2 6=2 := by norm_num [envy,model]
#print axioms comparison
#print axioms model
#print axioms modelExample
end LeanMathProofs.Range0951_1000.N0986
