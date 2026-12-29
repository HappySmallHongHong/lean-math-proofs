import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic

/-! Rings with fine nilpotents, Annali dell'Università di Ferrara 67 (2021)
231–241, Proposition 2.3 p.232.
https://www.math.ubbcluj.ro/~calu/NF-rev.pdf#page=2
NF on a product of at least two nonzero rings iff each component reduced. -/
namespace LeanMathProofs.Range1201_1250.N1209
def NF (R : Type*) [Ring R] := ∀ a : R, a ≠ 0 → IsNilpotent a →
  ∃ (u : Rˣ) (b : R), IsNilpotent b ∧ a=(u:R)+b

theorem product_iff {ι : Type*} [Nontrivial ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Nontrivial (R i)] :
    NF (∀ i, R i) ↔ ∀ i, IsReduced (R i) := by
  constructor
  · intro H i
    constructor
    intro a ha
    by_contra hne
    obtain ⟨j,hj⟩ := exists_ne i
    let f : ∀ k, R k := fun k => if h : k=i then h.symm ▸ a else 0
    have fi : f i=a := by simp [f]
    have fj : f j=0 := by simp [f,hj]
    have hfne : f≠0 := by
      intro E
      exact hne (fi.symm.trans (congrFun E i))
    obtain ⟨n,hn⟩ := ha
    have hnpos : n≠0 := by
      intro E
      subst n
      simp at hn
    have hfnil : IsNilpotent f := by
      refine ⟨n,?_⟩
      funext k
      by_cases hk : k=i
      · subst k
        simpa [Pi.pow_apply,fi] using hn
      · simp [Pi.pow_apply,f,hk,zero_pow hnpos]
    obtain ⟨u,b,hb,he⟩ := H f hfne hfnil
    have hb' : IsNilpotent (b j) := by
      obtain ⟨m,hm⟩ := hb
      exact ⟨m,by simpa [Pi.pow_apply] using congrFun hm j⟩
    have hU : IsUnit ((u : ∀ k,R k) j) := u.isUnit.map (Pi.evalRingHom R j)
    have H' : 0=(u : ∀ k,R k) j+b j := by simpa [fj] using congrFun he j
    have hEq : -(b j)=(u : ∀ k,R k) j := (eq_neg_of_add_eq_zero_left H'.symm).symm
    have hnU : IsNilpotent ((u : ∀ k,R k) j) := hEq ▸ hb'.neg
    exact hnU.not_isUnit hU
  · intro H a ha hn
    exfalso
    apply ha
    funext i
    letI : IsReduced (R i) := H i
    obtain ⟨n,hn⟩ := hn
    exact IsNilpotent.eq_zero ⟨n,by simpa [Pi.pow_apply] using congrFun hn i⟩

#print axioms product_iff
end LeanMathProofs.Range1201_1250.N1209
