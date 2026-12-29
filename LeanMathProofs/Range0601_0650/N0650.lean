import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Tactic.Linarith
/-! Horváth–Mendris, Effective Number Theory, Entropy 22(11)1273,
Def.1 (A,S,C,M-,B2): https://pmc.ncbi.nlm.nih.gov/articles/PMC7712163/pdf/#page=4
Canonical counting lists have nonnegative entries summing to their length.
Source's nonempty domains; the harmless empty counting list is also admitted.
-/
namespace LeanMathProofs.Range0601_0650.N0650
def canonical (l : List ℝ) : Prop := (∀ x ∈ l, 0 ≤ x) ∧ l.sum = l.length

structure ENF where
  count : List ℝ → ℝ
  additive : ∀ a b, canonical a → canonical b → count (a++b) = count a + count b
  symmetric : ∀ a b, canonical a → a.Perm b → count a = count b
  continuity : ∀ n, ContinuousOn (fun x : Fin n → ℝ => count (List.ofFn x))
    {x | canonical (List.ofFn x)}
  monotone : ∀ l m r a b ε, canonical (l ++ a :: m ++ b :: r) →
    a ≤ b → 0 ≤ ε → ε ≤ a →
    count (l ++ (a-ε) :: m ++ (b+ε) :: r) ≤ count (l ++ a :: m ++ b :: r)
  boundary : ∀ n : Nat, count ((n+1 : Nat) :: List.replicate n 0 : List ℝ) = 1

theorem singleton (N : ENF) : N.count [1] = 1 := by simpa using N.boundary 0

theorem uniform (N : ENF) (n : ℕ) (hn : 0 < n) :
    N.count (List.replicate n 1) = n := by
  have canon (k : ℕ) : canonical (List.replicate k (1:ℝ)) := by
    constructor
    · intro x hx
      have h := List.eq_of_mem_replicate hx
      subst x; norm_num
    · simp
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n; simpa using singleton N
    · have hi := ih (Nat.pos_of_ne_zero h)
      have heq := N.additive [1] (List.replicate n 1) (canon 1) (canon n)
      simp [List.replicate_succ,hi,singleton,Nat.cast_succ] at heq ⊢
      linarith

def boundedCount (l : List ℝ) : ℝ := (l.map (min 1)).sum

theorem transfer (a b e : ℝ) (hab : a ≤ b) (he : 0 ≤ e) :
    min 1 (a-e) + min 1 (b+e) ≤ min 1 a + min 1 b := by
  simp only [min_def]
  split <;> split <;> split <;> split <;> linarith

noncomputable def model : ENF where
  count := boundedCount
  additive := by intros; simp [boundedCount,List.map_append,List.sum_append]
  symmetric := by
    intro a b _ h
    exact (h.map (min 1)).sum_eq
  continuity := by
    intro n
    apply Continuous.continuousOn
    have h : (fun x : Fin n → ℝ => boundedCount (List.ofFn x)) =
        (fun x : Fin n → ℝ => ∑ i : Fin n, min 1 (x i)) := by
      funext x
      simp [boundedCount,List.map_ofFn,List.sum_ofFn]
    rw [h]
    exact continuous_finset_sum _ (fun i _ => continuous_const.min (continuous_apply i))
  monotone := by
    intro l m r a b ε _ hab he _
    simp [boundedCount,List.sum_append]
    linarith [transfer a b ε hab he]
  boundary := by
    intro n
    simp [boundedCount,List.map_replicate,List.sum_replicate]

theorem concrete : model.count [1/2,3/2] = 3/2 := by
  norm_num [model,boundedCount,min_def]
#print axioms singleton
#print axioms uniform
#print axioms transfer
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0601_0650.N0650
