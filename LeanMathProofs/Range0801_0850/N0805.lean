import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! Biba–Hliněná, Generated fuzzy implications and fuzzy preference
structures, Kybernetika 48(3), 2012, pp.457–458, §2 (additive FPS):
https://dml.cz/bitstream/handle/10338.dmlcz/142948/Kybernetika_48-2012-3_7.pdf#page=7
Strict preference, indifference, incomparability, and transposed strict
preference have total degree one. The indifference relation is reflexive
and symmetric. We prove the exact possible interval for large-preference
decomposition and that any selection in it realizes the large relation.
-/
namespace LeanMathProofs.Range0801_0850.N0805
def unit (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1
structure FPS (A : Type*) where
  p : A → A → ℝ
  i : A → A → ℝ
  j : A → A → ℝ
  pRange : ∀ a b, unit (p a b)
  iRange : ∀ a b, unit (i a b)
  jRange : ∀ a b, unit (j a b)
  iRefl : ∀ a, i a a = 1
  iSymm : ∀ a b, i a b = i b a
  total : ∀ a b, p a b + p b a + i a b + j a b = 1

variable {A : Type*}
def large (F : FPS A) (a b : A) : ℝ := F.p a b + F.i a b

theorem strictIrrefl (F : FPS A) (a : A) : F.p a a = 0 ∧ F.j a a = 0 := by
  have h := F.total a a
  rw [F.iRefl a] at h
  exact ⟨by linarith [(F.pRange a a).1,(F.jRange a a).1],
    by linarith [(F.pRange a a).1,(F.jRange a a).1]⟩

theorem incomparabilitySymm (F : FPS A) (a b : A) : F.j a b = F.j b a := by
  linarith [F.total a b,F.total b a,F.iSymm a b]

theorem interval (F : FPS A) (a b : A) :
    max 0 (large F a b + large F b a - 1) ≤ F.i a b ∧
      F.i a b ≤ min (large F a b) (large F b a) := by
  unfold large
  constructor
  · apply max_le (F.iRange a b).1
    linarith [F.total a b,(F.jRange a b).1,F.iSymm a b]
  · apply le_min
    · linarith [(F.pRange a b).1]
    · linarith [(F.pRange b a).1,F.iSymm a b]

noncomputable def reconstruct (r i : A → A → ℝ)
    (hr : ∀ a b, unit (r a b)) (hrr : ∀ a, r a a = 1)
    (hi : ∀ a b, max 0 (r a b + r b a - 1) ≤ i a b ∧ i a b ≤ min (r a b) (r b a))
    (his : ∀ a b, i a b = i b a) : FPS A where
  p a b := r a b - i a b
  i := i
  j a b := 1 - r a b - r b a + i a b
  pRange := by
    intro a b
    have h:=hi a b
    have h0 := le_trans (le_max_left 0 _) h.1
    have h1 := le_trans h.2 (min_le_left _ _)
    exact ⟨by linarith,by linarith [(hr a b).2]⟩
  iRange := by
    intro a b
    exact ⟨le_trans (le_max_left _ _) (hi a b).1,le_trans (le_trans (hi a b).2 (min_le_left _ _)) (hr a b).2⟩
  jRange := by
    intro a b
    have h0 := le_trans (le_max_right _ _) (hi a b).1
    have h1 := le_trans (hi a b).2 (min_le_left _ _)
    exact ⟨by linarith,by linarith [(hr b a).1]⟩
  iRefl := by
    intro a
    have h := le_trans (le_max_right 0 _) (hi a a).1
    have h' := le_trans (hi a a).2 (min_le_left _ _)
    linarith [hrr a]
  iSymm := his
  total := by intro a b; linarith [his a b]

theorem reconstructLarge (r i : A → A → ℝ) (hr : ∀ a b, unit (r a b)) (hrr : ∀ a, r a a = 1)
    (hi : ∀ a b, max 0 (r a b + r b a - 1) ≤ i a b ∧ i a b ≤ min (r a b) (r b a))
    (his : ∀ a b, i a b = i b a) (a b : A) :
    large (reconstruct r i hr hrr hi his) a b = r a b := by
  change r a b - i a b + i a b = r a b
  linarith

noncomputable def model : FPS Bool where
  p a b := if a=b then 0 else if a then 1/2 else 1/4
  i a b := if a=b then 1 else 1/8
  j a b := if a=b then 0 else 1/8
  pRange := by intro a b; cases a <;> cases b <;> norm_num [unit]
  iRange := by intro a b; cases a <;> cases b <;> norm_num [unit]
  jRange := by intro a b; cases a <;> cases b <;> norm_num [unit]
  iRefl := by intro a; simp
  iSymm := by intro a b; cases a <;> cases b <;> rfl
  total := by intro a b; cases a <;> cases b <;> norm_num

theorem concrete : large model true false = 5/8 ∧ large model false true = 3/8 := by norm_num [large,model]

#print axioms strictIrrefl
#print axioms incomparabilitySymm
#print axioms interval
#print axioms reconstructLarge
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0801_0850.N0805
