import Lean

/-! BG-algebras: Kim and Kim, On BG-algebras (2008),
https://doi.org/10.1515/dema-2008-0303 .
The three defining laws imply involutive right inversion and cancellation.
-/
namespace LeanMathProofs.Range0251_0300.N0264
structure BG (A : Type) where
  zero : A
  op : A → A → A
  self : ∀ x, op x x = zero
  rightZero : ∀ x, op x zero = x
  inverseRight : ∀ x y, op (op x y) (op zero y) = x

variable {A : Type} (B : BG A)
theorem doubleInverse (x : A) : B.op B.zero (B.op B.zero x) = x := by
  have h := B.inverseRight x x
  rw [B.self] at h
  exact h

theorem rightCancellation (x y z : A) (h : B.op x z = B.op y z) : x = y := by
  calc
    x = B.op (B.op x z) (B.op B.zero z) := (B.inverseRight x z).symm
    _ = B.op (B.op y z) (B.op B.zero z) := congrArg (fun t => B.op t (B.op B.zero z)) h
    _ = y := B.inverseRight y z

theorem zeroIff (x y : A) : B.op x y = B.zero ↔ x = y := by
  constructor
  · intro h
    apply rightCancellation B x y y
    rw [h, B.self]
  · intro h
    rw [h, B.self]

def model : BG Bool where
  zero := false
  op := Bool.xor
  self := by decide
  rightZero := by decide
  inverseRight := by decide

def table : Fin 3 → Fin 3 → Fin 3
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, _ => 2
  | 1, 0 => 1
  | 1, 1 => 0
  | 1, _ => 1
  | _, 0 => 2
  | _, 1 => 2
  | _, _ => 0

def nonBModel : BG (Fin 3) where
  zero := 0
  op := table
  self := by decide
  rightZero := by decide
  inverseRight := by decide

theorem notB : nonBModel.op (nonBModel.op 0 1) 2 ≠
    nonBModel.op 0 (nonBModel.op 2 (nonBModel.op 0 1)) := by decide

#print axioms nonBModel
#print axioms notB
#print axioms doubleInverse
#print axioms rightCancellation
#print axioms zeroIff
#print axioms model
end LeanMathProofs.Range0251_0300.N0264
