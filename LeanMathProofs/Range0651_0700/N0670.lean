import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Four postulates of convex-combination path evaluation functions.
Sosnowska–Skibski, IJCAI 2018, §3, Theorem 1:
https://ijcai.org/Proceedings/2018/0536.pdf#page=3
Weights and evaluations strictly positive for nonempty paths, as in the source.
Empty path is outside the original domain and unconstrained.
-/
namespace LeanMathProofs.Range0651_0700.N0670
def positive (w : List ℝ) : Prop := ∀ x ∈ w, 0 < x
structure PEF where
  f : List ℝ → ℝ
  range : ∀ w, w ≠ [] → positive w → 0 < f w
  normalization : ∀ n, 0 < n → f (List.replicate n 1) = n
  mono : ∀ u v a ε, positive u → positive v → 0 < a → 0 ≤ ε →
    f (u ++ a :: v) ≤ f (u ++ (a+ε) :: v)
  merge : ∀ u v a b, positive u → positive v → 0 < a → 0 < b →
    f (u ++ (a+b) :: v) ≤ f (u ++ a :: b :: v)
  relocation : ∀ u v a b ε, positive u → positive v → 0 < a → 0 < b →
    -a < ε → ε < b → f (u ++ a :: b :: v) = f (u ++ (a+ε) :: (b-ε) :: v)
  additivity : ∀ u v, u ≠ [] → v ≠ [] → positive u → positive v →
    f (u++v) = f u + f v

theorem midpoint (F : PEF) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    F.f [a] + F.f [b] = 2 * F.f [(a+b)/2] := by
  have h := F.relocation [] [] a b ((b-a)/2) (by simp [positive]) (by simp [positive])
    ha hb (by linarith) (by linarith)
  simp only [List.nil_append] at h
  rw [show a+(b-a)/2 = (a+b)/2 by ring, show b-(b-a)/2 = (a+b)/2 by ring] at h
  have h1 := F.additivity [a] [b] (by simp) (by simp)
    (by simpa [positive]) (by simpa [positive])
  have hm : 0 < (a+b)/2 := by linarith
  have h2 := F.additivity [(a+b)/2] [(a+b)/2] (by simp) (by simp)
    (by simp [positive]; linarith) (by simp [positive]; linarith)
  simp only [List.cons_append, List.nil_append] at h1 h2
  rw [h1,h2] at h
  linarith

theorem sumOfSingletons (F : PEF) (w : List ℝ) (hn : w ≠ []) (hp : positive w) :
    F.f w = (w.map fun x => F.f [x]).sum := by
  induction w with
  | nil => contradiction
  | cons a t ih =>
    have ha : positive [a] := by
      intro x hx
      simp only [List.mem_singleton] at hx
      subst x; exact hp _ (by simp)
    have ht : positive t := fun x hx => hp x (List.mem_cons_of_mem a hx)
    cases t with
    | nil => simp
    | cons b t =>
      have h := F.additivity [a] (b::t) (by simp) (by simp) ha ht
      simp only [List.cons_append,List.nil_append] at h
      rw [h,ih (by simp) ht]
      rfl

noncomputable def model (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) : PEF where
  f w := α*w.sum+(1-α)*w.length
  range := by
    intro w hn hw
    have nonneg (w : List ℝ) (hw : positive w) : 0 ≤ w.sum := by
      induction w with
      | nil => simp
      | cons a t ih =>
        rw [List.sum_cons]
        exact add_nonneg (le_of_lt (hw a (by simp))) (ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)))
    have hs : 0 < w.sum := by
      cases w with
      | nil => contradiction
      | cons a t =>
        rw [List.sum_cons]
        exact add_pos_of_pos_of_nonneg (hw a (by simp)) (nonneg t (fun x hx => hw x (List.mem_cons_of_mem _ hx)))
    have hl : 0 < (w.length : ℝ) := by
      exact_mod_cast List.length_pos_iff.mpr hn
    by_cases h : α = 0
    · simp [h,hl]
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne h0 (Ne.symm h)) hs)
        (mul_nonneg (by linarith) hl.le)
  normalization := by intro n hn; simp; ring
  mono := by
    intro u v a ε _ _ _ hε
    simp only [List.sum_append,List.sum_cons,List.length_append,List.length_cons,Nat.cast_add,Nat.cast_one]
    nlinarith [mul_nonneg h0 hε]
  merge := by
    intro u v a b _ _ _ _
    simp only [List.sum_append,List.sum_cons,List.length_append,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith
  relocation := by
    intro u v a b ε _ _ _ _ _ _
    simp only [List.sum_append,List.sum_cons,List.length_append,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring
  additivity := by
    intro u v _ _ _ _
    simp only [List.sum_append,List.length_append,Nat.cast_add]
    ring

theorem concrete : (model (1/2) (by norm_num) (by norm_num)).f [2,4] = 4 := by
  norm_num [model]
#print axioms midpoint
#print axioms sumOfSingletons
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0651_0700.N0670
