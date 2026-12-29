import Mathlib.Order.Lattice
import Mathlib.Data.Finset.Basic
/-! Lipparini, Universal specialization semilattices,
https://arxiv.org/abs/2207.11745 . Join semilattice and a compatible
coarser preorder. Derive a semilattice congruence via mutual
specialization. -/
namespace LeanMathProofs.Range0451_0500.N0497
structure SS (A : Type) [SemilatticeSup A] where
  R : A→A→Prop
  coarser : ∀ a b,a≤b→R a b
  trans : ∀ a b c,R a b→R b c→R a c
  supClosed : ∀ a b c,R a c→R b c→R (a⊔b) c
variable {A : Type} [SemilatticeSup A] (S : SS A)
def equiv (a b : A) := S.R a b∧S.R b a
theorem supMono (a b c d : A) (h : S.R a b) (k : S.R c d) : S.R (a⊔c) (b⊔d) :=
  S.supClosed a c _ (S.trans a b _ h (S.coarser _ _ le_sup_left))
   (S.trans c d _ k (S.coarser _ _ le_sup_right))
theorem congruence (a b c d : A) (h : equiv S a b) (k : equiv S c d) :
    equiv S (a⊔c) (b⊔d) := ⟨supMono S a b c d h.1 k.1,supMono S b a d c h.2 k.2⟩
def model : SS (Finset Bool) where
  R := fun a b=> (a=∅ ∨ b.Nonempty)
  coarser := by
    intro a b h
    by_cases he : a=∅
    · exact Or.inl he
    · exact Or.inr ((Finset.nonempty_iff_ne_empty.mpr he).mono h)
  trans := by
    intro a b c h k
    rcases h with h|h
    · exact Or.inl h
    · rcases k with k|k
      · exact False.elim (Finset.nonempty_iff_ne_empty.mp h k)
      · exact Or.inr k
  supClosed := by
    intro a b c h k
    rcases h with h|h
    · rcases k with k|k
      · left; simp [h,k]
      · exact Or.inr k
    · exact Or.inr h
theorem strictlyCoarser : model.R {true} {false} ∧ ¬ ({true} : Finset Bool)≤{false} := by
  constructor
  · exact Or.inr (Finset.singleton_nonempty _)
  · intro h; have ht := h (Finset.mem_singleton_self true); simp at ht
#print axioms supMono
#print axioms congruence
#print axioms model
#print axioms strictlyCoarser
end LeanMathProofs.Range0451_0500.N0497
