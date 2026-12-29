import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic

/-! Hani A. Khashan and Ali H. Handam, (Weakly) n-nil cleanness of the
ring Z_m, Proposition 2 (p.31).
https://dergipark.org.tr/tr/download/article-file/594409#page=3
A nonempty finite product is weakly n-nil-clean iff all factors are
weakly n-nil-clean and all but possibly one are n-nil-clean.
We formalize exactly the source finite product characterization, with no
commutation hypothesis on the decompositions. -/
namespace LeanMathProofs.Range1101_1150.N1141

variable {R : Type*} [Ring R]
def Plus (n : ℕ) (a : R) : Prop := ∃ q e : R, IsNilpotent q ∧ e^n=e ∧ a=q+e
def Minus (n : ℕ) (a : R) : Prop := ∃ q e : R, IsNilpotent q ∧ e^n=e ∧ a=q-e
def Clean (n : ℕ) (R : Type*) [Ring R] : Prop := ∀ a : R, Plus n a
def Weak (n : ℕ) (R : Type*) [Ring R] : Prop := ∀ a : R, Plus n a ∨ Minus n a

theorem minus_neg_iff (n : ℕ) (a : R) : Minus n (-a) ↔ Plus n a := by
  constructor
  · rintro ⟨q,e,hq,he,h⟩
    refine ⟨-q,e,hq.neg,he,?_⟩
    calc a = -(-a) := by simp
         _ = _ := by rw [h]; abel
  · rintro ⟨q,e,hq,he,h⟩
    refine ⟨-q,e,hq.neg,he,?_⟩
    rw [h]; abel

section Product
variable {I : Type*} [Fintype I] (A : I → Type*) [∀ i, Ring (A i)]

theorem nilpotent_pi_iff (q : ∀ i,A i) : IsNilpotent q ↔ ∀ i, IsNilpotent (q i) := by
  constructor
  · rintro ⟨k,hk⟩ i
    exact ⟨k,congrFun hk i⟩
  · intro h
    classical
    choose k hk using h
    let m := Finset.univ.sup k
    refine ⟨m,funext fun i => ?_⟩
    have hle : k i ≤ m := Finset.le_sup (f := k) (Finset.mem_univ i)
    change (q i)^m=0
    rw [← Nat.add_sub_of_le hle,pow_add,hk,zero_mul]

theorem plus_pi_iff (n : ℕ) (a : ∀ i,A i) : Plus n a ↔ ∀ i, Plus n (a i) := by
  constructor
  · rintro ⟨q,e,hq,he,h⟩ i
    exact ⟨q i,e i,(nilpotent_pi_iff A q).mp hq i,congrFun he i,congrFun h i⟩
  · intro h
    classical
    choose q e hq he ha using h
    exact ⟨q,e,(nilpotent_pi_iff A q).mpr hq,funext he,funext ha⟩

theorem minus_pi_iff (n : ℕ) (a : ∀ i,A i) : Minus n a ↔ ∀ i, Minus n (a i) := by
  rw [← neg_neg a,minus_neg_iff,plus_pi_iff]
  simp only [Pi.neg_apply,← minus_neg_iff,neg_neg]

theorem weak_product_iff [Nonempty I] (n : ℕ) :
    Weak n (∀ i,A i) ↔ ∃ k : I, Weak n (A k) ∧ ∀ j : I, j≠k → Clean n (A j) := by
  classical
  constructor
  · intro h
    have hw : ∀ i, Weak n (A i) := by
      intro i a
      let x : ∀ j,A j := fun j => if hji : i=j then hji ▸ a else 0
      have hx : x i=a := by simp [x]
      rcases h x with hp|hm
      · exact Or.inl (hx ▸ (plus_pi_iff A n x).mp hp i)
      · exact Or.inr (hx ▸ (minus_pi_iff A n x).mp hm i)
    by_cases hc : ∀ i, Clean n (A i)
    · let k : I := Classical.choice inferInstance
      exact ⟨k,hw k,fun j _ => hc j⟩
    · push_neg at hc
      obtain ⟨k,hk⟩ := hc
      refine ⟨k,hw k,?_⟩
      intro j hj
      by_contra hnj
      unfold Clean at hk hnj
      push_neg at hk hnj
      obtain ⟨a,ha⟩ := hk
      obtain ⟨b,hb⟩ := hnj
      let x : ∀ i,A i := fun i => if hki : k=i then hki ▸ a else
          if hji : j=i then hji ▸ (-b) else 0
      have hxa : x k=a := by simp [x]
      have hxb : x j=-b := by simp [x,Ne.symm hj]
      rcases h x with hp|hm
      · exact ha (hxa ▸ (plus_pi_iff A n x).mp hp k)
      · exact hb ((minus_neg_iff n b).mp (hxb ▸ (minus_pi_iff A n x).mp hm j))
  · rintro ⟨k,hk,hc⟩ a
    rcases hk (a k) with hp|hm
    · left
      rw [plus_pi_iff A]
      intro i
      by_cases hi : i=k
      · subst i; exact hp
      · exact hc i hi (a i)
    · right
      rw [minus_pi_iff A]
      intro i
      by_cases hi : i=k
      · subst i; exact hm
      · have h := (minus_neg_iff n (-a i)).mpr (hc i hi (-a i))
        simpa only [neg_neg] using h

#print axioms minus_neg_iff
#print axioms nilpotent_pi_iff
#print axioms plus_pi_iff
#print axioms minus_pi_iff
#print axioms weak_product_iff
end Product
end LeanMathProofs.Range1101_1150.N1141
