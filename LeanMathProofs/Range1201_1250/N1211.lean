import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic

/-! Călugăreanu, Rings with very few nilpotents, An. Ştiinţ. Univ. Al. I.
Cuza Iaşi 64(1) (2018) 145–149, §3 p.147 (before Theorem 3.1).
https://math.ubbcluj.ro/~calu/3ni.pdf#page=3
If exactly one nonzero nilpotent t exists, then t²=0=2t and {0,t}
is a two-sided nil ideal. We prove the result without indecomposability. -/
namespace LeanMathProofs.Range1201_1250.N1211
theorem structure_of_unique {R : Type*} [Ring R] (t : R)
    (ht : t≠0) (hn : IsNilpotent t)
    (H : ∀ z : R, IsNilpotent z → z=0 ∨ z=t) :
    t*t=0 ∧ t+t=0 ∧ ∀ r : R,
      (r*t=0 ∨ r*t=t) ∧ (t*r=0 ∨ t*r=t) := by
  have ht2 : t*t=0 := by
    have hnil : IsNilpotent (t*t) := by simpa [pow_two] using hn.pow_of_pos (n:=2) (by decide)
    rcases H _ hnil with h|h
    · exact h
    · exfalso
      obtain ⟨n,hn⟩ := hn
      have hp : ∀ n : ℕ, 0<n → t^n=t := by
        intro n
        induction n with
        | zero => omega
        | succ n ih =>
          intro _
          by_cases hn : n=0
          · simp [hn]
          · rw [pow_succ,ih (Nat.pos_of_ne_zero hn),h]
      by_cases hnzero : n=0
      · subst n
        have h1 : (1:R)=0 := by simpa using hn
        exact ht (by calc t=t*1 := by simp
                          _=0 := by rw [h1,mul_zero])
      · exact ht ((hp n (Nat.pos_of_ne_zero hnzero)).symm.trans hn)
  have htadd : t+t=0 := by
    rcases H (-t) hn.neg with h|h
    · exact False.elim (ht (neg_eq_zero.mp h))
    · calc t+t=t+(-t) := by rw [h]
           _=0 := by simp
  refine ⟨ht2,htadd,?_⟩
  intro r
  have htrt : t*r*t=0 := by
    have hsq : (t*r*t)*(t*r*t)=0 := by
      calc (t*r*t)*(t*r*t)=t*r*(t*t)*r*t := by noncomm_ring
           _=0 := by simp [ht2]
    rcases H _ ⟨2,by simpa [pow_two] using hsq⟩ with h|h
    · exact h
    · exfalso
      let e := t*r
      have he : e*e=e := by
        dsimp [e]
        calc (t*r)*(t*r)=((t*r)*t)*r := by noncomm_ring
             _=t*r := by rw [h]
      have et : e*t=t := h
      have te : t*e=0 := by dsimp [e]; rw [←mul_assoc,ht2,zero_mul]
      let y := (1-e)*r*e
      have hy : y*y=0 := by
        dsimp [y]
        have hy' : e*(1-e)=0 := by rw [mul_sub,mul_one,he,sub_self]
        calc ((1-e)*r*e)*((1-e)*r*e)=(1-e)*r*(e*(1-e))*r*e := by noncomm_ring
             _=0 := by simp [hy']
      have ty : t*y=e := by
        dsimp [y]
        have ht' : t*(1-e)=t := by simp [mul_sub,te]
        calc t*((1-e)*r*e)=(t*(1-e))*r*e := by noncomm_ring
             _=e := by rw [ht']; exact he
      have hne : e≠0 := by intro he'; rw [he',zero_mul] at et; exact ht et.symm
      rcases H y ⟨2,by simpa [pow_two] using hy⟩ with hy'|hy'
      · exact hne (by rw [hy',mul_zero] at ty; exact ty.symm)
      · exact hne (by rw [hy',ht2] at ty; exact ty.symm)
  constructor
  · apply H
    refine ⟨2,?_⟩
    rw [pow_two,show (r*t)*(r*t)=r*(t*r*t) by noncomm_ring,htrt,mul_zero]
  · apply H
    refine ⟨2,?_⟩
    rw [pow_two,show (t*r)*(t*r)=(t*r*t)*r by noncomm_ring,htrt,zero_mul]

#print axioms structure_of_unique
end LeanMathProofs.Range1201_1250.N1211
