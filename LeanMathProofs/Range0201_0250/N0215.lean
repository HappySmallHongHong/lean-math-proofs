import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/- Source: https://onlinelibrary.wiley.com/doi/10.1155/2014/151472
BS fuzzy norm N1–N5 (additional regularity N6/N7 not part of basic definition).
Limit-to-one encoded using monotonicity and supremum 1. Prove reflection
symmetry, balanced level estimates, and construct a step fuzzy norm on R.
-/
namespace LeanMathProofs.Range0201_0250.N0215
structure FN (V : Type) [AddCommGroup V] [Module ℝ V] where
  N : V→ℝ→ℝ
  range : ∀ x t,0≤N x t∧N x t≤1
  zeroTime : ∀ x t,t≤0→N x t=0
  sep : ∀ x,(∀ t,0<t→N x t=1)↔x=0
  scale : ∀ x c t,c≠0→N (c•x) t=N x (t/|c|)
  tri : ∀ x y t s,min (N x t) (N y s)≤N (x+y) (t+s)
  mono : ∀ x t s,t≤s→N x t≤N x s
  supOne : ∀ x q,q<1→∃ t,q<N x t
theorem reflect {V} [AddCommGroup V] [Module ℝ V] (F : FN V) (x : V) (t : ℝ) :
    F.N (-x) t=F.N x t := by
  simpa using F.scale x (-1) t (by norm_num)
theorem balanced {V} [AddCommGroup V] [Module ℝ V] (F : FN V) (x : V) (c t : ℝ)
    (ht:0<t) (hc:|c|≤1) : F.N x t≤F.N (c•x) t := by
  by_cases h:c=0
  · subst c; rw [zero_smul,(F.sep 0).mpr rfl t ht]; exact (F.range x t).2
  · rw [F.scale x c t h]
    apply F.mono
    have hcPos : 0 < |c| :=abs_pos.mpr h
    apply (le_div_iff₀ hcPos).mpr
    nlinarith
noncomputable def stepN (x t : ℝ) : ℝ := if 0<t∧|x|≤t then 1 else 0
noncomputable def witness : FN ℝ where
  N := stepN
  range := by intro x t; unfold stepN; split <;> norm_num
  zeroTime := by intro x t h; simp [stepN,not_lt.mpr h]
  sep := by
    intro x; constructor
    · intro h
      by_cases hx:x=0
      · exact hx
      · have hp : 0 < |x| :=abs_pos.mpr hx
        have hh:=h (|x|/2) (by linarith)
        have hn : ¬ |x| ≤ |x|/2 :=by linarith
        simp [stepN,hn] at hh
    · intro h t ht; subst x; simp [stepN,ht,le_of_lt ht]
  scale := by
    intro x c t hc
    have hp : 0 < |c| :=abs_pos.mpr hc
    have e : (0<t∧|c*x|≤t) ↔ (0<t/|c|∧|x|≤t/|c|) := by
      rw [abs_mul,div_pos_iff_of_pos_right hp,le_div_iff₀ hp,mul_comm |x|]
    change (if 0<t∧|c*x|≤t then (1:ℝ) else 0) = (if 0<t/|c|∧|x|≤t/|c| then 1 else 0)
    simp only [e]
  tri := by
    intro x y t s
    by_cases h1:0<t∧|x|≤t <;> by_cases h2:0<s∧|y|≤s
    · have h3:0<t+s∧|x+y|≤t+s:=⟨by linarith [h1.1,h2.1],le_trans (abs_add_le x y) (add_le_add h1.2 h2.2)⟩
      simp [stepN,h1,h2,h3]
    · simp [stepN,h1,h2]; split <;> norm_num
    · simp [stepN,h1,h2]; split <;> norm_num
    · simp [stepN,h1,h2]; split <;> norm_num
  mono := by
    intro x t s h
    by_cases h1:0<t∧|x|≤t
    · have h2:0<s∧|x|≤s:=⟨lt_of_lt_of_le h1.1 h,le_trans h1.2 h⟩
      simp [stepN,h1,h2]
    · unfold stepN; rw [if_neg h1]; split <;> norm_num
  supOne := by
    intro x q h
    have hp : 0 < |x| + 1 := by linarith [abs_nonneg x]
    exact ⟨|x|+1,by simp [stepN,h,hp]⟩
#print axioms reflect
#print axioms balanced
#print axioms witness
end LeanMathProofs.Range0201_0250.N0215
