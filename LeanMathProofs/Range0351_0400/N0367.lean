import Lean
/-! Cornejo and Sankappanavar, Implication Zroupoids and Identities of Associative Type,
https://arxiv.org/abs/1710.10559 . The two defining identities generalize
De Morgan algebras. On the involutive subvariety one obtains the left
identity 0'; a noninvolutive concrete model distinguishes the full variety.
-/
namespace LeanMathProofs.Range0351_0400.N0367
structure IZ (A : Type) where
  zero : A
  op : A → A → A
  law : ∀ x y z, op (op x y) z=op (op (op (op z zero) x) (op (op y z) zero)) zero
  zeroDouble : op (op zero zero) zero=zero

variable {A : Type} (I : IZ A)
def prime (x : A) := I.op x I.zero

theorem doubleRelation (x : A) :
    prime I (prime I x)=prime I (prime I (I.op (prime I I.zero) x)) := by
  have h := I.law x I.zero I.zero
  unfold prime
  rw [I.zeroDouble] at h
  exact h

theorem leftIdentityInvolutive (h : ∀ x : A, prime I (prime I x)=x) (x : A) :
    I.op (prime I I.zero) x=x := by
  have e := doubleRelation I x
  rw [h,h] at e
  exact e.symm

def table (a b : Fin 3) : Fin 3 := if a=2 ∧ b=2 then 1 else 0

def model : IZ (Fin 3) where
  zero := 0
  op := table
  law := by decide
  zeroDouble := by decide

theorem notInvolutive : prime model (prime model 2) ≠ 2 := by decide

#print axioms doubleRelation
#print axioms leftIdentityInvolutive
#print axioms model
#print axioms notInvolutive
end LeanMathProofs.Range0351_0400.N0367
