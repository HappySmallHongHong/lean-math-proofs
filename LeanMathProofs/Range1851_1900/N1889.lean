import Mathlib
/-! DML16 pp100–107 Theorem3.1 proof p104. General composition of two involutions conjugated to its inverse by the first, exact cycle reversal under iteration, and explicit alternating paired cycles. No structure coefficient formula claim. -/
namespace LeanMathProofs.Range1851_1900.N1889
variable {X : Type*}
def pq (p q : X → X) := p ∘ q
theorem conjugate (p q : X → X) (hp : Function.Involutive p) (hq : Function.Involutive q) (x : X) :
    pq p q (p (pq p q x))=p x := by
  unfold pq
  simp only [Function.comp_apply]
  rw [hp (q x),hq x]
theorem reverse_step (p q : X → X) (hp : Function.Involutive p) (hq : Function.Involutive q)
    (x y : X) (h : pq p q x=y) : pq p q (p y)=p x := by rw [←h,conjugate p q hp hq]
theorem reverse_cycle (p q : X → X) (hp : Function.Involutive p) (hq : Function.Involutive q)
    (x : X) (n : ℕ) :
    (pq p q)^[n] (p ((pq p q)^[n] x))=p x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply',conjugate p q hp hq,ih]
def a (x : Fin 4 × Bool) := (x.1,!x.2)
def b (x : Fin 4 × Bool) := if x.2 then (x.1+1,false) else (x.1-1,true)
theorem involutions : Function.Involutive a ∧ Function.Involutive b := by
  constructor <;> rintro ⟨i,j⟩ <;> fin_cases i <;> cases j <;> decide
theorem paired (i : Fin 4) :
    pq a b (i,true)=(i+1,true) ∧ pq a b (i,false)=(i-1,false) := by simp [pq,a,b]
#print axioms LeanMathProofs.Range1851_1900.N1889.conjugate
#print axioms LeanMathProofs.Range1851_1900.N1889.reverse_step
#print axioms LeanMathProofs.Range1851_1900.N1889.reverse_cycle
#print axioms LeanMathProofs.Range1851_1900.N1889.involutions
#print axioms LeanMathProofs.Range1851_1900.N1889.paired
end LeanMathProofs.Range1851_1900.N1889
