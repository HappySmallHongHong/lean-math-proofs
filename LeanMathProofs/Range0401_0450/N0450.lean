import Lean
/-! Bucciarelli and Salibra, pure Boolean-like algebras of dimension n,
n≥3 specialization (n=2 is term equivalent to ordinary Boolean algebra).
https://iris.unive.it/retrieve/e4239ddd-8170-7180-e053-3705fe0a3322/new_main-revised-21-10-2019-version.pdf#page=10 .
B0–B4 expressed using finite-index families. -/
namespace LeanMathProofs.Range0401_0450.N0450
structure NBA (n : Nat) (A : Type) where
  e : Fin n→A
  q : A→(Fin n→A)→A
  select : ∀ i xs, q (e i) xs=xs i
  const : ∀ y x, q y (fun _=>x)=x
  diag : ∀ y (xs : Fin n→Fin n→A), q y (fun i=>q y (xs i))=q y (fun i=>xs i i)
  interchange : ∀ y (a : Fin n→A) (m : Fin n→Fin n→A),
    q y (fun i=>q (a i) (m i))=q (q y a) (fun j=>q y (fun i=>m i j))
  recon : ∀ y, q y e=y
variable {n : Nat} {A : Type} (B : NBA n A)
theorem separatedConstants (i j : Fin n) (h : i≠j) (he : B.e i=B.e j) : ∀ x y : A,x=y := by
  intro x y
  let xs : Fin n→A := fun k=>if k=i then x else y
  have hh := congrArg (fun z=>B.q z xs) he
  change B.q (B.e i) xs=B.q (B.e j) xs at hh
  rw [B.select,B.select] at hh
  simpa [xs,Ne.symm h] using hh
theorem absorption (y : A) (xs : Fin n→A) : B.q y (fun _=>B.q y xs)=B.q y xs :=
  B.diag y (fun _=>xs)
def model : NBA 3 (Fin 3) where
  e := id
  q := fun y xs=>xs y
  select := by intros; rfl
  const := by intros; rfl
  diag := by intros; rfl
  interchange := by intros; rfl
  recon := by intros; rfl
#print axioms separatedConstants
#print axioms absorption
#print axioms model
end LeanMathProofs.Range0401_0450.N0450
