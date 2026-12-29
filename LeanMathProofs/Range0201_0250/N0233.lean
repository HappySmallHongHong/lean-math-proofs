import Mathlib.Logic.Relation
import Mathlib.Tactic.NormNum

namespace LeanMathProofs.Range0201_0250.N0233
-- State is (number of plus signs, number of minus signs).
inductive Step : ℕ × ℕ → ℕ × ℕ → Prop where
  | plusPlus (p m : ℕ) : Step (p+2,m) (p+1,m)
  | minusMinus (p m : ℕ) : Step (p,m+2) (p+1,m)
  | mixed (p m : ℕ) : Step (p+1,m+1) (p,m+1)

private theorem parity_step {s t : ℕ×ℕ} (h : Step s t) : s.2%2=t.2%2 := by
  cases h <;> simp

theorem parity_invariant {s t : ℕ×ℕ} (h : Relation.ReflTransGen Step s t) :
    s.2%2=t.2%2 := by
  induction h with
  | refl => rfl
  | tail h hs ih => exact ih.trans (parity_step hs)

theorem solution (p m : ℕ) (h : Relation.ReflTransGen Step (1000,999) (p,m))
    (hone : p+m=1) : p=0 ∧ m=1 := by
  have hp := parity_invariant h
  norm_num at hp
  omega

theorem progress (p m : ℕ) (h : 2≤p+m) :
    ∃ t : ℕ×ℕ, Step (p,m) t := by
  cases p with
  | zero =>
    have hm : m=m-2+2 := by omega
    rw [hm]
    exact ⟨(1,m-2),Step.minusMinus 0 (m-2)⟩
  | succ p =>
    cases p with
    | zero =>
      have hm : m=m-1+1 := by omega
      rw [hm]
      exact ⟨(0,m-1+1),Step.mixed 0 (m-1)⟩
    | succ p => exact ⟨(p+1,m),Step.plusPlus p m⟩
private theorem decreases {a b : ℕ × ℕ} (h : Step a b) :
    b.1+b.2+1=a.1+a.2 := by cases h <;> simp <;> omega

theorem terminates (p m : ℕ) (h : 0<p+m) : ∃ t : ℕ×ℕ,
    Relation.ReflTransGen Step (p,m) t ∧ t.1+t.2=1 := by
  let P := fun n : ℕ => ∀ p m : ℕ, p+m=n → 0<n →
    ∃ t : ℕ×ℕ, Relation.ReflTransGen Step (p,m) t ∧ t.1+t.2=1
  have hp : ∀ n, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p m he hn
      by_cases h1 : n=1
      · exact ⟨(p,m),Relation.ReflTransGen.refl,by omega⟩
      · obtain ⟨t,hs⟩ := progress p m (by omega)
        have hd := decreases hs
        obtain ⟨u,hu,hend⟩ := ih (t.1+t.2) (by omega) t.1 t.2 rfl (by omega)
        exact ⟨u,(Relation.ReflTransGen.single hs).trans hu,hend⟩
  exact hp _ p m rfl h
end LeanMathProofs.Range0201_0250.N0233
#print axioms LeanMathProofs.Range0201_0250.N0233.solution
#print axioms LeanMathProofs.Range0201_0250.N0233.progress

#print axioms LeanMathProofs.Range0201_0250.N0233.terminates
