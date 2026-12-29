import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
/-! Koşan and Matczuk, On Fusible Rings, arXiv:1901.00152,
Definition 2.1 and Lemma 2.11, https://arxiv.org/pdf/1901.00152#page=4 .
Commutative case: left-regular and right-regular coincide. Every nonzero a
admits a regular multiplier s with sa = c+w, c a zero-divisor, w regular. -/
namespace LeanMathProofs.Range0951_1000.N0975
def Regular {R : Type*} [CommRing R] (a : R) : Prop :=
  ∀ x : R, x*a=0 → x=0
def ZeroDivisor {R : Type*} [CommRing R] (a : R) : Prop :=
  ∃ x : R, x≠0 ∧ x*a=0
def Laws (R : Type*) [CommRing R] : Prop :=
  ∀ a : R, a≠0 → ∃ s c w : R, Regular s ∧ ZeroDivisor c ∧ Regular w ∧ s*a=c+w
private theorem regPower {R : Type*} [CommRing R] {w : R} (hw : Regular w) (k : ℕ) :
    Regular (w^k) := by
  induction k with
  | zero => intro x hx; simpa using hx
  | succ k ih =>
    intro x hx
    rw [pow_succ,← mul_assoc] at hx
    exact ih _ (hw _ hx)
theorem reduced {R : Type*} [CommRing R] (h : Laws R) (a : R) (ha : IsNilpotent a) : a=0 := by
  by_contra hn
  obtain ⟨s,c,w,_hs,⟨x,hx,hxc⟩,hw,hdec⟩ := h a hn
  obtain ⟨k,hak⟩ := ha
  have hpow : (s*a)^k=0 := by rw [mul_pow,hak,mul_zero]
  have e : x*(s*a)=x*w := by rw [hdec,mul_add,hxc,zero_add]
  have ee (n : ℕ) : x*(s*a)^n=x*w^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        x*(s*a)^(n+1)=(x*(s*a))*(s*a)^n := by ring
        _=(x*w)*(s*a)^n := by rw [e]
        _=(x*(s*a)^n)*w := by ring
        _=(x*w^n)*w := by rw [ih]
        _=x*w^(n+1) := by ring
  have hzero : x*w^k=0 := by rw [← ee k,hpow,mul_zero]
  exact hx (regPower hw k x hzero)
theorem domainModel (R : Type*) [CommRing R] [IsDomain R] : Laws R := by
  intro a ha
  refine ⟨1,0,a,?_,⟨1,one_ne_zero,by simp⟩,?_,by simp⟩
  · intro x hx; simpa using hx
  · intro x hx
    exact (mul_eq_zero.mp hx).resolve_right ha

private theorem regular_pair {a b : ℚ} (ha : a≠0) (hb : b≠0) :
    Regular ((a,b) : ℚ×ℚ) := by
  intro x hx
  have h1 := congrArg Prod.fst hx
  have h2 := congrArg Prod.snd hx
  change x.1*a=0 at h1
  change x.2*b=0 at h2
  exact Prod.ext ((mul_eq_zero.mp h1).resolve_right ha) ((mul_eq_zero.mp h2).resolve_right hb)
theorem nonDomainModel : Laws (ℚ×ℚ) := by
  rintro ⟨a,b⟩ hab
  by_cases ha : a=0
  · have hb : b≠0 := by intro h; apply hab; exact Prod.ext ha h
    refine ⟨(1,1),(-1,0),(1,b),regular_pair one_ne_zero one_ne_zero,?_,
      regular_pair one_ne_zero hb,?_⟩
    · refine ⟨(0,1),by decide,?_⟩
      apply Prod.ext <;> norm_num
    · apply Prod.ext <;> simp [ha]
  · by_cases hb : b=0
    · refine ⟨(1,1),(0,-1),(a,1),regular_pair one_ne_zero one_ne_zero,?_,
        regular_pair ha one_ne_zero,?_⟩
      · refine ⟨(1,0),by decide,?_⟩
        apply Prod.ext <;> norm_num
      · apply Prod.ext <;> simp [hb]
    · refine ⟨(1,1),(0,0),(a,b),regular_pair one_ne_zero one_ne_zero,?_,
        regular_pair ha hb,?_⟩
      · refine ⟨(1,0),by decide,?_⟩
        apply Prod.ext <;> norm_num
      · apply Prod.ext <;> simp
theorem nonDomainWitness :
    ((1,0) : ℚ×ℚ)≠0 ∧ ((0,1) : ℚ×ℚ)≠0 ∧ ((1,0) : ℚ×ℚ)*(0,1)=0 := by
  refine ⟨by decide,by decide,?_⟩
  apply Prod.ext <;> norm_num
theorem excludedZMod4 : ¬ Laws (ZMod 4) := by
  intro h
  have e : IsNilpotent (2 : ZMod 4) := ⟨2,by decide⟩
  exact (by decide : (2 : ZMod 4)≠0) (reduced h 2 e)
#print axioms reduced
#print axioms domainModel
#print axioms nonDomainModel
#print axioms nonDomainWitness
#print axioms excludedZMod4
end LeanMathProofs.Range0951_1000.N0975
