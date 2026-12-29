import Lean
/-! Abstract clone, the arity-sorted universal algebra presentation:
Fujii, A Unified Framework for Notions of Algebraic Theory,
https://arxiv.org/abs/1904.08541 .
Projections and substitution (including arity zero if inhabited).
Variable renaming is functorial and commutes with simultaneous substitution.
-/
namespace LeanMathProofs.Range0351_0400.N0383
structure Clone where
  Op : Nat → Type
  proj : ∀ n, Fin n → Op n
  sub : ∀ {n m}, Op n → (Fin n → Op m) → Op m
  projection : ∀ n m i (g : Fin n → Op m), sub (proj n i) g = g i
  identity : ∀ n (f : Op n), sub f (proj n) = f
  assoc : ∀ n m k (f : Op n) (g : Fin n → Op m) (h : Fin m → Op k),
    sub (sub f g) h = sub f (fun i => sub (g i) h)

variable (C : Clone)
def rename {n m : Nat} (f : C.Op n) (s : Fin n→Fin m) : C.Op m :=
  C.sub f (fun i => C.proj m (s i))

theorem renameCompose {n m k : Nat} (f : C.Op n) (s : Fin n→Fin m) (t : Fin m→Fin k) :
    rename C (rename C f s) t = rename C f (fun i => t (s i)) := by
  unfold rename
  rw [C.assoc]
  congr 1
  funext i
  exact C.projection m k (s i) _

theorem renameSubstitute {n m k : Nat} (f : C.Op n) (g : Fin n→C.Op m) (s : Fin m→Fin k) :
    rename C (C.sub f g) s = C.sub f (fun i => rename C (g i) s) := by
  exact C.assoc n m k f g _

def model : Clone where
  Op := Fin
  proj := fun _ i => i
  sub := fun i g => g i
  projection := by intros; rfl
  identity := by intros; rfl
  assoc := by intros; rfl

theorem nonemptyUnary : Nonempty (model.Op 1)  := ⟨(0 : Fin 1)⟩

#print axioms renameCompose
#print axioms renameSubstitute
#print axioms model
#print axioms nonemptyUnary
end LeanMathProofs.Range0351_0400.N0383
