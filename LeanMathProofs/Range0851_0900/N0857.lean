import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-! Nowak–Radzik solidarity value axioms, as presented in
"A Dividend-Based Approach to the Solidarity Value: Structural
Decomposition and Axiomatic Characterizations", Operations Research
Forum (2026), Definition 1, Axiom 7 and Theorem 1:
https://link.springer.com/article/10.1007/s43069-026-00638-x
Two-player transferable-utility games (a,b,c are singleton and grand
coalition values; empty coalition has worth zero). Average-null differs
from the Shapley null-player condition: for a two-player coalition the
average marginal contribution is c-(a+b)/2. Efficiency, additivity,
symmetry and average-null are explicit; full two-player characterization.
-/
namespace LeanMathProofs.Range0851_0900.N0857
structure Value where
  first : ℝ → ℝ → ℝ → ℝ
  second : ℝ → ℝ → ℝ → ℝ
  efficient : ∀ a b c, first a b c + second a b c = c
  addFirst : ∀ a b c d e f, first (a+d) (b+e) (c+f) = first a b c + first d e f
  addSecond : ∀ a b c d e f, second (a+d) (b+e) (c+f) = second a b c + second d e f
  symmetric : ∀ a c, first a a c = second a a c
  avgNullFirst : ∀ a b c, a=0 → c-(a+b)/2=0 → first a b c=0
  avgNullSecond : ∀ a b c, b=0 → c-(a+b)/2=0 → second a b c=0

theorem unique (V : Value) (a b c : ℝ) :
    V.first a b c = (a-b+2*c)/4 ∧ V.second a b c=(b-a+2*c)/4 := by
  let r := c-(a+b)/2
  have eqA : V.second a 0 (a/2)=0 := V.avgNullSecond _ _ _ rfl (by ring)
  have eqB : V.first 0 b (b/2)=0 := V.avgNullFirst _ _ _ rfl (by ring)
  have ha := V.efficient a 0 (a/2)
  have hb := V.efficient 0 b (b/2)
  have hr := V.efficient 0 0 r
  have he := V.symmetric 0 r
  have h1 := (V.addFirst a 0 (a/2) 0 b (b/2))
  have h2 := (V.addFirst (a+0) (0+b) (a/2+b/2) 0 0 r)
  have h3 := (V.addSecond a 0 (a/2) 0 b (b/2))
  have h4 := (V.addSecond (a+0) (0+b) (a/2+b/2) 0 0 r)
  have ec : a/2+b/2+r=c := by dsimp [r]; ring
  simp only [add_zero,zero_add] at h1 h2 h3 h4
  rw [ec,h1] at h2
  rw [ec,h3] at h4
  constructor <;> dsimp [r] at * <;> linarith

noncomputable def model : Value where
  first a b c := (a-b+2*c)/4
  second a b c := (b-a+2*c)/4
  efficient := by intros; ring
  addFirst := by intros; ring
  addSecond := by intros; ring
  symmetric := by intros; ring
  avgNullFirst := by intros; linarith
  avgNullSecond := by intros; linarith

/-- A classical null player may get a positive solidarity payoff:
v({0})=0, v({1})=4, v({0,1})=4. -/
theorem nullButPaid : model.first 0 4 4=1 := by norm_num [model]

#print axioms unique
#print axioms model
#print axioms nullButPaid
end LeanMathProofs.Range0851_0900.N0857
