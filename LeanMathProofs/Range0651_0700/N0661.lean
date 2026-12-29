import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Grabisch–Roubens, An axiomatic approach to the concept of interaction
among players in cooperative games, IJGT 28 (1999) 547–565,
https://doi.org/10.1007/s001820050125 .
Fujimoto–Kojadinovic–Marichal exposition:
https://orbilu.uni.lu/bitstream/10993/2839/1/CardinalProbabilisticInteractionIndices.pdf#page=11
Two-player specialization of the Shapley interaction axioms: linearity,
symmetry, dummy, singleton efficiency, recursive axiom R1.
The one-player index on a game of worth a is a (dummy). Thus R1
reduces to the difference of the restricted single-player worths.
-/
namespace LeanMathProofs.Range0651_0700.N0661
structure Index where
  left : ℝ → ℝ → ℝ → ℝ
  right : ℝ → ℝ → ℝ → ℝ
  pair : ℝ → ℝ → ℝ → ℝ
  addL : ∀ a b c x y z, left (a+x) (b+y) (c+z) = left a b c + left x y z
  addR : ∀ a b c x y z, right (a+x) (b+y) (c+z) = right a b c + right x y z
  addP : ∀ a b c x y z, pair (a+x) (b+y) (c+z) = pair a b c + pair x y z
  scaleL : ∀ r a b c, left (r*a) (r*b) (r*c) = r*left a b c
  scaleR : ∀ r a b c, right (r*a) (r*b) (r*c) = r*right a b c
  scaleP : ∀ r a b c, pair (r*a) (r*b) (r*c) = r*pair a b c
  sym : ∀ a b c, left a b c = right b a c
  symP : ∀ a b c, pair a b c = pair b a c
  dummyL : ∀ a b, left a b (a+b) = a
  dummyR : ∀ a b, right a b (a+b) = b
  dummyP : ∀ a b, pair a b (a+b) = 0
  efficient : ∀ a b c, left a b c + right a b c = c
  recPair : ∀ a b c, pair a b c = (c-b)-a

theorem unique (I : Index) (a b c : ℝ) :
    I.left a b c = (a+c-b)/2 ∧ I.right a b c = (b+c-a)/2 ∧
    I.pair a b c = c-a-b := by
  have hl := I.addL a b (a+b) 0 0 (c-a-b)
  have hr := I.addR a b (a+b) 0 0 (c-a-b)
  have hs := I.sym 0 0 (c-a-b)
  have hd := I.efficient 0 0 (c-a-b)
  have ea : a+0 = a := by ring
  have eb : b+0 = b := by ring
  have ec : a+b+(c-a-b) = c := by ring
  rw [ea,eb,ec,I.dummyL] at hl
  rw [ea,eb,ec,I.dummyR] at hr
  refine ⟨by linarith,by linarith,?_⟩
  rw [I.recPair]
  ring

noncomputable def model : Index where
  left a b c := (a+c-b)/2
  right a b c := (b+c-a)/2
  pair a b c := c-a-b
  addL := by intros; ring
  addR := by intros; ring
  addP := by intros; ring
  scaleL := by intros; ring
  scaleR := by intros; ring
  scaleP := by intros; ring
  sym := by intros; ring
  symP := by intros; ring
  dummyL := by intros; ring
  dummyR := by intros; ring
  dummyP := by intros; ring
  efficient := by intros; ring
  recPair := by intros; ring

theorem complementarity : model.left 0 0 1 = 1/2 ∧ model.right 0 0 1 = 1/2 ∧
    model.pair 0 0 1 = 1 := by norm_num [model]
#print axioms unique
#print axioms model
#print axioms complementarity
end LeanMathProofs.Range0651_0700.N0661
