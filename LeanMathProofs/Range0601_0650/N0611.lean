import Mathlib.Tactic.FinCases

/-! Orthogonal groupoids of Bonzio–Chajda–Ledda, Definition 4,
https://arxiv.org/pdf/1810.09341#page=4
Proof of idempotence, antitonicity of the induced relation, and left absorption.
-/
namespace LeanMathProofs.Range0601_0650.N0611
structure OG (A : Type*) where
  op : A → A → A
  neg : A → A
  one : A
  invol : ∀ a, neg (neg a) = a
  zeroLeft : ∀ a, op (neg one) a = a
  oneRight : ∀ a, op a one = one
  complement : ∀ a, op a (neg a) = one
  uniqueTop : ∀ a z, op a z = z → op (neg a) z = z → z = one
  orth : ∀ x y z, op (op (neg (op (neg (op z y)) (op z x))) (neg (op z y))) (neg z) = neg z
  absorbL : ∀ a b, op a (op a b) = op a b
  absorbR : ∀ a b, op b (op a b) = op a b

theorem idem (G : OG A) (a : A) : G.op a a = a := by
  have h := G.absorbR (G.neg G.one) a
  simpa only [G.zeroLeft] using h

theorem orthSimplified (G : OG A) (a b : A) :
    G.op (G.neg (G.op (G.neg a) b)) a = a := by
  have h := G.orth b b (G.neg a)
  rw [G.invol] at h
  have hc := G.complement (G.neg (G.op (G.neg a) b))
  rw [G.invol] at hc
  rw [hc, G.zeroLeft] at h
  exact h

theorem antitone (G : OG A) {a b : A} (h : G.op a b = b) :
    G.op (G.neg b) (G.neg a) = G.neg a := by
  have h' := orthSimplified G (G.neg a) b
  simpa only [G.invol, h] using h'

theorem oneLeft (G : OG A) (a : A) : G.op G.one a = G.one := by
  exact G.uniqueTop _ _ (G.absorbL _ _) (G.zeroLeft _)

def model : OG Bool where
  op := (· || ·)
  neg := Bool.not
  one := true
  invol := by decide
  zeroLeft := by decide
  oneRight := by decide
  complement := by decide
  uniqueTop := by decide
  orth := by decide
  absorbL := by decide
  absorbR := by decide

#print axioms idem
#print axioms antitone
#print axioms oneLeft
#print axioms model
end LeanMathProofs.Range0601_0650.N0611
