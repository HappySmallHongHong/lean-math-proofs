import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic

/-! Khashan–Handam (2017), (Weakly) n-nil cleanness of the ring Z_m,
Definition 2 and Proposition 3, pp.31–32.
https://dergipark.org.tr/en/download/article-file/594409#page=3
The converse as printed fails already at n=3 in Z/3Z. The hypothesis
on principal right ideals of nonunits holds; all elements are tripotent;
but 1 cannot equal u+v with u ∈ 1±Nil(R) and v²=1.
A valid restricted converse is proved for nonunit elements, under the
source right-ideal hypothesis. The forward implication remains valid. -/
namespace LeanMathProofs.Corrections.C0032
variable {R : Type*} [Ring R]

def Weak (m : ℕ) : Prop :=
  ∀ a : R, ∃ q s : R, IsNilpotent q ∧ s^(m+1)=s ∧ (a=q+s ∨ a=q-s)

def RightHyp : Prop :=
  ∀ a : R, ¬IsUnit a → ∀ e : R, (∃ t : R, e=a*t) →
    IsIdempotentElem e → e=0 ∨ e=1

def NilInvolutionAt (m : ℕ) (a : R) : Prop :=
  ∃ q v : R, IsNilpotent q ∧ v^m=1 ∧ a=(1+q)+v

theorem original_forward (m : ℕ) (h : ∀ a : R, NilInvolutionAt m a) :
    Weak (R := R) m := by
  intro a
  obtain ⟨q,v,hq,hv,ha⟩ := h (a+1)
  refine ⟨q,v,hq, by rw [pow_succ,hv,one_mul],Or.inl ?_⟩
  calc a = (a+1)-1 := by abel
       _ = _ := by rw [ha]; abel

private theorem potent_idem {m : ℕ} (hm : 0<m) {s : R} (hs : s^(m+1)=s) :
    IsIdempotentElem (s^m) := by
  change s^m*s^m=s^m
  rw [← pow_add,show m+m=m+1+(m-1) by omega,pow_add,hs,← pow_succ',Nat.sub_add_cancel (by omega : 1≤m)]

theorem corrected_nonunits {m : ℕ} (hm : 0<m) (hmEven : Even m)
    (hw : Weak (R := R) m) (hr : RightHyp (R := R))
    (a : R) (ha : ¬IsUnit a) : NilInvolutionAt m a := by
  obtain ⟨q,s,hq,hs,hd⟩ := hw (a-1)
  have hneg : (-s)^(m+1)=-s := by
    calc
      (-s)^(m+1) = s^m*(-s) := by rw [pow_succ,hmEven.neg_pow]
      _ = -(s^(m+1)) := by rw [pow_succ,mul_neg]
      _ = -s := by rw [hs]
  have hde : ∃ t : R, t^(m+1)=t ∧ a=(1+q)+t := by
    rcases hd with h|h
    · refine ⟨s,hs,?_⟩
      calc a=(a-1)+1 := by abel
           _ = _ := by rw [h]; abel
    · refine ⟨-s,hneg,?_⟩
      calc a=(a-1)+1 := by abel
           _ = _ := by rw [h]; abel
  obtain ⟨t,ht,hat⟩ := hde
  let p := t^m
  have hp : p*p=p := potent_idem hm ht
  have htp : t*p=t := by dsimp [p]; rwa [← pow_succ']
  obtain ⟨u,hu⟩ := hq.isUnit_one_add
  change (u:R)=1+q at hu
  have hAu : a=(u:R)+t := by rwa [hu]
  have hprod : a*(1-p)=(u:R)*(1-p) := by rw [hAu,add_mul,mul_sub t,mul_one,htp,sub_self,add_zero]
  let f := (u:R)*(1-p)*(↑u⁻¹:R)
  have hf : f*f=f := by
    dsimp [f]
    calc
      _ = (u:R)*(1-p)*((↑u⁻¹:R)*(u:R))*(1-p)*(↑u⁻¹:R) := by noncomm_ring
      _ = (u:R)*((1-p)*(1-p))*(↑u⁻¹:R) := by rw [Units.inv_mul,mul_one,mul_assoc (u:R)]
      _ = _ := by rw [show (1-p)*(1-p)=1-p from by calc
          _=1-p-p+p*p := by noncomm_ring
          _=_ := by rw [hp]; abel]
  have hfe : f=a*((1-p)*(↑u⁻¹:R)) := by dsimp [f]; rw [← hprod,mul_assoc]
  rcases hr a ha f ⟨_,hfe⟩ hf with h0|h1
  · have hq0 : 1-p=0 := by
      calc
        _ = (↑u⁻¹:R)*f*(u:R) := by
          dsimp [f]
          calc
            _ = ((↑u⁻¹:R)*(u:R))*(1-p)*((↑u⁻¹:R)*(u:R)) := by rw [Units.inv_mul,one_mul,mul_one]
            _ = _ := by simp only [mul_assoc]
        _ = 0 := by rw [h0,mul_zero,zero_mul]
    exact ⟨q,t,hq,(sub_eq_zero.mp hq0).symm,hat⟩
  · have hq1 : 1-p=1 := by
      calc
        _ = (↑u⁻¹:R)*f*(u:R) := by
          dsimp [f]
          calc
            _ = ((↑u⁻¹:R)*(u:R))*(1-p)*((↑u⁻¹:R)*(u:R)) := by rw [Units.inv_mul,one_mul,mul_one]
            _ = _ := by simp only [mul_assoc]
        _ = 1 := by rw [h1,mul_one,Units.inv_mul]
    have hp0 : p=0 := by
      calc p=1-(1-p) := by abel
           _=0 := by rw [hq1,sub_self]
    have ht0 : t=0 := by rw [hp0,mul_zero] at htp; exact htp.symm
    exfalso
    apply ha
    rw [hAu,ht0,add_zero]
    exact u.isUnit

theorem counterexample :
    Weak (R := ZMod 3) 2 ∧ RightHyp (R := ZMod 3) ∧
      ¬ (∀ a : ZMod 3, NilInvolutionAt 2 a) := by
  refine ⟨?_,?_,?_⟩
  · intro a
    refine ⟨0,a,IsNilpotent.zero,?_,Or.inl (by simp)⟩
    fin_cases a <;> decide
  · intro a ha e ⟨t,ht⟩ _
    have h0 : a=0 := by
      by_contra hn
      exact ha (isUnit_iff_ne_zero.mpr hn)
    exact Or.inl (by simpa [h0] using ht)
  · intro h
    obtain ⟨q,v,hq,hv,he⟩ := h 1
    have hq0 : q=0 := hq.eq_zero
    have hv0 : v=0 := by rw [hq0,add_zero] at he; exact add_left_cancel (show (1:ZMod 3)+v=1+0 by rw [← he,add_zero])
    rw [hv0,zero_pow (by decide : 2≠0)] at hv
    exact zero_ne_one hv

#print axioms original_forward
#print axioms corrected_nonunits
#print axioms counterexample
end LeanMathProofs.Corrections.C0032
