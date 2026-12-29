import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Basic
/-! Anderson and Smith, Weakly prime ideals, Houston J. Math. 29(4) (2003),
weakly prime proper ideal and square-zero consequence.
https://www.math.uh.edu/~hjm/Vol29-4.html -/
namespace LeanMathProofs.Range1051_1100.N1099
variable {R:Type*} [CommRing R]
def WeakPrime (I:Ideal R) : Prop :=
  I≠⊤ ∧ ∀ a b:R, a*b≠0 → a*b∈I → a∈I ∨ b∈I
def ProductPrime (I:Ideal R) : Prop := ∀ a b:R,a*b∈I → a∈I ∨ b∈I
theorem zero_witness_annihilates (I:Ideal R) (h:WeakPrime I)
    {a b:R} (ha:a∉I) (hb:b∉I) (hab:a*b∈I) :
    a*b=0 ∧ (∀ i∈I,a*i=0 ∧ b*i=0) := by
  have Z:a*b=0 := by by_contra ne;exact (h.2 a b ne hab).elim ha hb
  refine ⟨Z,?_⟩
  intro i hi
  have H (x y:R) (hx:x∉I) (hy:y∉I) (hxy:x*y=0) : x*i=0 := by
    have hyi:y+i∉I:=fun H=>hy (by simpa using I.sub_mem H hi)
    have M:x*(y+i)∈I:=by rw [mul_add,hxy,zero_add];exact I.mul_mem_left x hi
    by_contra N
    have NZ:x*(y+i)≠0:=by simpa [mul_add,hxy] using N
    exact (h.2 x (y+i) NZ M).elim hx hyi
  exact ⟨H a b ha hb Z,H b a hb ha (by rwa [mul_comm])⟩
theorem square_zero (I:Ideal R) (h:WeakPrime I) (hn:¬ProductPrime I) :
    ∀ i∈I,∀ j∈I,i*j=0 := by
  classical
  simp only [ProductPrime] at hn; push_neg at hn
  obtain ⟨a,b,hab,ha,hb⟩:=hn
  obtain ⟨Z,H⟩:=zero_witness_annihilates I h ha hb hab
  intro i hi j hj
  have A:a+i∉I:=fun H=>ha (by simpa using I.sub_mem H hi)
  have B:b+j∉I:=fun H=>hb (by simpa using I.sub_mem H hj)
  have E:(a+i)*(b+j)=i*j:=by
    calc
      _=a*b+a*j+b*i+i*j:=by ring
      _=_:=by rw [Z,(H j hj).1,(H i hi).2];ring
  have M:(a+i)*(b+j)∈I:=by rw [E];exact I.mul_mem_left i hj
  by_contra ne
  exact (h.2 (a+i) (b+j) (by rwa [E]) M).elim A B
theorem zero_model : WeakPrime (⊥:Ideal (ZMod 4)) ∧ ¬ProductPrime (⊥:Ideal (ZMod 4)) := by
  constructor
  · refine ⟨?_,?_⟩
    · intro H
      have M:(1:ZMod 4)∈(⊥:Ideal (ZMod 4)):=by rw [H];simp
      exact (by decide : (1:ZMod 4)≠0) (by simpa using M)
    · intro a b ne mem
      exact (ne (by simpa using mem)).elim
  · intro h
    have H:=h (2:ZMod 4) 2 (by simp; decide)
    rcases H with H|H <;> exact (by simp; decide : (2:ZMod 4)∉(⊥:Ideal (ZMod 4))) H
def I4 : Ideal (ZMod 4) := Ideal.span ({2}:Set (ZMod 4))
theorem mem_I4 (x:ZMod 4) : x∈I4 ↔ x=0 ∨ x=2 := by
  rw [I4,Ideal.mem_span_singleton']
  have H:∀ x:ZMod 4,(∃ a:ZMod 4,a*2=x) ↔ x=0∨x=2:=by decide
  exact H x
theorem nonzero_model : WeakPrime I4 ∧ (2:ZMod 4)∈I4 ∧ (2:ZMod 4)≠0 := by
  refine ⟨⟨?_,?_⟩,?_,by decide⟩
  · intro H
    have M:(1:ZMod 4)∈I4:=by rw [H];simp
    rw [mem_I4] at M
    exact M.elim (by decide) (by decide)
  · intro a b ne mem
    simp only [mem_I4] at mem ⊢
    have H:∀ a b:ZMod 4,a*b≠0 → (a*b=0∨a*b=2) → (a=0∨a=2)∨b=0∨b=2:=by decide
    exact H a b ne mem
  · rw [mem_I4];decide
#print axioms nonzero_model
#print axioms zero_witness_annihilates
#print axioms square_zero
#print axioms zero_model
end LeanMathProofs.Range1051_1100.N1099
