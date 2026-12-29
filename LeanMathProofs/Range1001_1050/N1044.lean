import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Basic
/-! On weakly semiprime ideals of commutative rings, Definition 2.1,
Theorems 2.3, 2.5, 2.6 (corrected equivalence), 2.7 and 2.8.
https://www.ayman-badawi.com/2016%20%20publications/AS%20in%20printII%20%20On%20weakly%20semiprime%20ideals%20of%20commutative%20rings.pdf -/
namespace LeanMathProofs.Range1001_1050.N1044
variable {R:Type*} [CommRing R]
def WeakSemi (I:Ideal R) : Prop := I≠⊤ ∧ ∀ a:R,a^2≠0 → a^2∈I → a∈I
def Semi (I:Ideal R) : Prop := ∀ a:R,a^2∈I→a∈I
def Unbreakable (I:Ideal R) (a:R) : Prop := a^2=0 ∧ a∉I
theorem shifted (I:Ideal R) (h:WeakSemi I) {a i:R} (ha:Unbreakable I a) (hi:i∈I) :
    (a+i)^2=0 ∧ (a-i)^2=0 := by
  have Hp:a+i∉I := fun H=>ha.2 (by simpa using I.sub_mem H hi)
  have Hm:a-i∉I := fun H=>ha.2 (by simpa using I.add_mem H hi)
  have Ep:(a+i)^2∈I := by
    rw [show (a+i)^2=a^2+(2*a+i)*i by ring,ha.1,zero_add]
    exact I.mul_mem_left _ hi
  have Em:(a-i)^2∈I := by
    rw [show (a-i)^2=a^2+(i-2*a)*i by ring,ha.1,zero_add]
    exact I.mul_mem_left _ hi
  exact ⟨by by_contra H;exact Hp (h.2 _ H Ep),by by_contra H;exact Hm (h.2 _ H Em)⟩
theorem square_all (I:Ideal R) (h:WeakSemi I) (hn:¬Semi I)
    (h2:(2:R)=0 ∨ ∀ x:R,2*x=0→x=0) : ∀ i∈I,i^2=0 := by
  classical
  simp only [Semi] at hn; push_neg at hn
  obtain ⟨a,ha,na⟩:=hn
  have A:a^2=0:=by by_contra H;exact na (h.2 a H ha)
  intro i hi
  obtain ⟨Hp,Hm⟩:=shifted I h ⟨A,na⟩ hi
  rcases h2 with H|H
  · have E:(a+i)^2=a^2+2*a*i+i^2:=by ring
    rw [A,H,zero_mul,zero_mul,zero_add,zero_add] at E
    rw [←E,Hp]
  · apply H
    calc
      2*i^2=(a+i)^2+(a-i)^2-2*a^2:=by ring
      _=0:=by rw [Hp,Hm,A];ring
theorem corrected_equiv (I:Ideal R) (hp:I≠⊤)
    (h2:(2:R)=0 ∨ ∀ x:R,2*x=0→x=0) :
    (WeakSemi I ∧ ¬Semi I) ↔ ((∀ x:R,x^2∈I→x^2=0) ∧ ∃ a:R,Unbreakable I a) := by
  constructor
  · rintro ⟨h,hn⟩
    refine ⟨?_,?_⟩
    · intro x hx
      by_contra N
      exact N (square_all I h hn h2 x (h.2 x N hx))
    · classical
      simp only [Semi] at hn; push_neg at hn
      obtain ⟨a,ha,na⟩:=hn
      exact ⟨a,by by_contra H;exact na (h.2 a H ha),na⟩
  · rintro ⟨h, a, ha, na⟩
    refine ⟨⟨hp,fun x ne mem => (ne (h x mem)).elim⟩,?_⟩
    intro H; exact na (H a (by rw [ha];exact I.zero_mem))
theorem cross_zero (I J:Ideal R) (hI:WeakSemi I) (hJ:WeakSemi J)
    (nI:¬Semi I) (nJ:¬Semi J) (h2:∀ x:R,2*x=0→x=0) (i j:R) (hi:i∈I) (hj:j∈J) :
    i*j=0 := by
  have Hi:=square_all I hI nI (Or.inr h2) i hi
  have Hj:=square_all J hJ nJ (Or.inr h2) j hj
  by_cases H:j∈I
  · have K:=square_all I hI nI (Or.inr h2) (i+j) (I.add_mem hi H)
    apply h2
    calc
      2*(i*j)=(i+j)^2-i^2-j^2:=by ring
      _=0:=by rw [K,Hi,Hj];ring
  · have K:=(shifted I hI ⟨Hj,H⟩ hi).1
    apply h2
    calc
      2*(i*j)=(j+i)^2-j^2-i^2:=by ring
      _=0:=by rw [K,Hj,Hi];ring
theorem printed_reverse_counterexample :
    (⊥:Ideal ℚ)≠⊤ ∧ (∀ x:ℚ,x^2∈(⊥:Ideal ℚ)→x^2=0) ∧
      Semi (⊥:Ideal ℚ) ∧ (∀ x:ℚ,2*x=0→x=0) := by
  refine ⟨?_,by intro x h;simpa using h,?_,?_⟩
  · intro H
    have M:(1:ℚ)∈(⊥:Ideal ℚ):=by rw [H];simp
    simp at M
  · intro a h
    have H:a^2=0:=by simpa using h
    simpa using pow_eq_zero H
  · intro x h;linarith
-- Nonzero weakly semiprime example which is neither semiprime nor weakly prime.
def I16 : Ideal (ZMod 16) := Ideal.span ({8}:Set (ZMod 16))
theorem mem_I16 (x:ZMod 16) : x∈I16 ↔ x=0 ∨ x=8 := by
  rw [I16,Ideal.mem_span_singleton']
  have H:∀ x:ZMod 16,(∃ a:ZMod 16,a*8=x) ↔ x=0∨x=8:=by decide
  exact H x
theorem model : WeakSemi I16 ∧ ¬Semi I16 ∧ (8:ZMod 16)∈I16 ∧
    (8:ZMod 16)≠0 ∧ (2:ZMod 16)∉I16 ∧ (4:ZMod 16)∉I16 ∧ (2*4:ZMod 16)∈I16 := by
  refine ⟨⟨?_,?_⟩,?_,?_,by decide,?_,?_,?_⟩
  · intro H
    have M:(1:ZMod 16)∈I16:=by rw [H];simp
    rw [mem_I16] at M
    exact M.elim (by decide) (by decide)
  · intro x ne mem
    rw [mem_I16] at mem
    have H:∀ x:ZMod 16,x^2≠8:=by decide
    exact (mem.elim ne (H x)).elim
  · intro H
    have M:(4:ZMod 16)^2∈I16:=(mem_I16 _).mpr (Or.inl (by decide))
    have R:= (mem_I16 _).mp (H 4 M)
    exact R.elim (by decide) (by decide)
  · rw [mem_I16];decide
  · rw [mem_I16];decide
  · rw [mem_I16];decide
  · rw [mem_I16];decide
#print axioms mem_I16
#print axioms model
#print axioms shifted
#print axioms square_all
#print axioms corrected_equiv
#print axioms cross_zero
#print axioms printed_reverse_counterexample
end LeanMathProofs.Range1001_1050.N1044
