import Lean
/-! Matsushita, Product of complete, continuous extensive structures,
A1–A8 (total concatenation scope),
https://link.springer.com/content/pdf/10.1007/s11238-008-9116-0.pdf#page=3 .
A2 is automatic for total operations. Archimedean condition for
strictly positive increments. Not claiming continuum completeness. -/
namespace LeanMathProofs.Range0551_0600.N0558
def repeatOp {A : Type} (op : A→A→A) (e a : A) : Nat→A
  | 0=>e
  | n+1=>op (repeatOp op e a n) a
structure ES (A : Type) where
  e : A
  op : A→A→A
  R : A→A→Prop -- weak greater-than
  total : ∀ a b,R a b∨R b a
  trans : ∀ a b c,R a b→R b c→R a c
  monoR : ∀ a b c,R a b↔R (op a c) (op b c)
  monoL : ∀ a b c,R a b↔R (op c a) (op c b)
  assoc : ∀ a b c,R (op (op a b) c) (op a (op b c))∧R (op a (op b c)) (op (op a b) c)
  solvability : ∀ a b,¬R b a→∃ c,R a (op b c)∧¬R b (op b c)
  identity : ∀ a,R (op e a) a∧R a (op e a)∧R (op a e) a∧R a (op a e)
  positivity : ∀ a b,¬(R a e∧R e a)→¬R b (op a b)
  arch : ∀ a b,¬R e a→∃ n,¬R b (repeatOp op e a n)
variable {A : Type} (S : ES A)
theorem strictTranslation (a b c : A) (h : ¬S.R b a) :
    ¬S.R (S.op b c) (S.op a c)∧¬S.R (S.op c b) (S.op c a) :=
  ⟨fun k=>h ((S.monoR b a c).mpr k),fun k=>h ((S.monoL b a c).mpr k)⟩
theorem sumStrict (a b c d : A) (h : ¬S.R b a) (k : S.R c d) : ¬S.R (S.op b d) (S.op a c) := by
  intro ht
  have h1 := (S.monoL c d b).mp k
  have h2 := S.trans _ _ _ h1 ht
  exact (strictTranslation S a b c h).1 h2
theorem repeatNat (a n : Nat) : repeatOp (·+·) 0 a n=n*a := by
  induction n with
  | zero=>simp [repeatOp]
  | succ n ih=>simp [repeatOp,ih,Nat.succ_mul]
def model : ES Nat where
  e:=0
  op:=(·+·)
  R:=(·≥·)
  total:=fun a b=>Nat.le_total b a
  trans:=fun a b c h k=>Nat.le_trans k h
  monoR:=by intro a b c; omega
  monoL:=by intro a b c; omega
  assoc:=by intro a b c; omega
  solvability:=by intro a b h; exact ⟨a-b,by omega,by omega⟩
  identity:=by intro a; omega
  positivity:=by intro a b h; omega
  arch:=by
    intro a b ha
    refine ⟨b+1,?_⟩
    rw [repeatNat]
    have hp : 1≤a := by omega
    have h:=Nat.mul_le_mul_left (b+1) hp
    omega
#print axioms strictTranslation
#print axioms sumStrict
#print axioms model
end LeanMathProofs.Range0551_0600.N0558
