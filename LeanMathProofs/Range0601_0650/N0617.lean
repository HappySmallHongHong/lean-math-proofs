import Mathlib.Data.Fin.Basic
/-! Ternary Menger algebras of ranks ≥2, Nongmanee and Leeratanavalee,
Mathematics 9 (2021), 553, Definition 1, Example 1(i), Proposition 1.
https://www.mdpi.com/2227-7390/9/5/553/pdf?version=1615443392#page=3
The diagonal operation satisfies the two ternary associativity laws.
-/
namespace LeanMathProofs.Range0601_0650.N0617
structure TM (A : Type*) (n : Nat) where
  inhabited : Nonempty A
  op : A → (Fin (n+2) → A) → (Fin (n+2) → A) → A
  superMid : ∀ a b c d e, op (op a b c) d e = op a (fun i => op (b i) c d) e
  superRight : ∀ a b c d e, op (op a b c) d e = op a b (fun i => op (c i) d e)

def diagonal (M : TM A n) (a b c : A) := M.op a (fun _ => b) (fun _ => c)

theorem diagonalAssociative (M : TM A n) (a b c d e : A) :
    diagonal M (diagonal M a b c) d e = diagonal M a (diagonal M b c d) e ∧
    diagonal M (diagonal M a b c) d e = diagonal M a b (diagonal M c d e) := by
  exact ⟨M.superMid _ _ _ _ _, M.superRight _ _ _ _ _⟩

def model (n : Nat) : TM (Bool × Bool) n where
  inhabited := ⟨(false,false)⟩
  op a _ c := (a.1, (c (Fin.last (n+1))).2)
  superMid := by intros; rfl
  superRight := by intros; rfl

theorem usesLastEntry :
    (model 0).op (false,false) (fun _ => (false,false)) (fun i => (false, i == 1)) =
    (false,true) := by decide
#print axioms diagonalAssociative
#print axioms model
#print axioms usesLastEntry
end LeanMathProofs.Range0601_0650.N0617
