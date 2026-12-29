import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-! Dichotomous Rasch model from the axiom of specific objectivity.
Rasch's argument as presented by J. M. Linacre, 
https://rasch.org/rmt/rmt11a.htm and Rasch's own account
https://www.rasch.org/memo18.htm . Strictly positive finite odds, sample-free
comparison of persons for all items, equivalently multiplicative
person/item factors. We prove exact factorization, parameter identification
up to common scaling, and cancellation of ability in the ratio of the
two equal-total response patterns (independent pair responses). -/
namespace LeanMathProofs.Range0951_1000.N0974
structure Rasch (P I : Type*) where
  odds : P→I→ℝ
  positive : ∀ p i, 0<odds p i
  objective : ∀ p q i j, odds p i/odds q i=odds p j/odds q j

variable {P I : Type*}
theorem factored (R : Rasch P I) (q : P) (j : I) (p : P) (i : I) :
    R.odds p i=(R.odds p j/R.odds q j)*R.odds q i := by
  have h := R.objective p q i j
  exact (div_eq_iff (R.positive q i).ne').mp h

theorem itemObjective (R : Rasch P I) (p q : P) (i j : I) :
    R.odds p i/R.odds p j=R.odds q i/R.odds q j := by
  rw [factored R q j p i]
  have h := R.positive p j
  have h' := R.positive q j
  field_simp [h.ne',h'.ne']
  ring

theorem uniqueScaling (R : Rasch P I) (p0 : P) (a b : P→ℝ) (c d : I→ℝ)
    (ha : ∀ p, 0<a p) (hb : ∀ p, 0<b p)
    (hc : ∀ i, 0<c i) (_hd : ∀ i, 0<d i)
    (hf : ∀ p i, R.odds p i=a p*c i) (hg : ∀ p i, R.odds p i=b p*d i)
    (i0 : I) :
    (∀ p, b p = (b p0/a p0)*a p) ∧ (∀ i, d i = (a p0/b p0)*c i) := by
  have hdi : ∀ i, d i = (a p0/b p0)*c i := by
    intro i
    have h := (hf p0 i).symm.trans (hg p0 i)
    field_simp [(hb p0).ne']
    nlinarith
  refine ⟨?_,hdi⟩
  intro p
  have h := (hf p i0).symm.trans (hg p i0)
  rw [hdi i0] at h
  have hh : b p*a p0 = b p0*a p := by
    have h' : a p*c i0*b p0 = b p*a p0*c i0 := by
      field_simp [(hb p0).ne'] at h
      linarith
    exact mul_right_cancel₀ (hc i0).ne' (by linarith)
  field_simp [(ha p0).ne']
  exact hh

noncomputable def success (R : Rasch P I) (p : P) (i : I) : ℝ :=
  R.odds p i/(1+R.odds p i)
noncomputable def failure (R : Rasch P I) (p : P) (i : I) : ℝ :=
  1/(1+R.odds p i)

theorem pairPatternRatio (R : Rasch P I) (p q : P) (i j : I) :
    (success R p i*failure R p j)/(failure R p i*success R p j)=R.odds q i/R.odds q j := by
  have hi := R.positive p i
  have hj := R.positive p j
  have hi' : 0<1+R.odds p i := by linarith
  have hj' : 0<1+R.odds p j := by linarith
  rw [←itemObjective R p q i j]
  unfold success failure
  field_simp [hi.ne',hj.ne',hi'.ne',hj'.ne']

def model (a : P→ℝ) (b : I→ℝ) (ha : ∀ p,0<a p) (hb : ∀ i,0<b i) : Rasch P I where
  odds p i := a p*b i
  positive := by intro p i; exact mul_pos (ha p) (hb i)
  objective := by intro p q i j; field_simp [(ha q).ne',(hb i).ne',(hb j).ne']; ring

noncomputable def concrete : Rasch Bool Bool :=
  model (fun p=>if p then 2 else 1) (fun i=>if i then 3 else 1)
    (by intro p; cases p <;> norm_num) (by intro i; cases i <;> norm_num)
theorem nontrivial :
    success concrete true true=6/7 ∧ success concrete false false=1/2 := by
  norm_num [success,concrete,model]

#print axioms factored
#print axioms itemObjective
#print axioms uniqueScaling
#print axioms pairPatternRatio
#print axioms model
#print axioms concrete
#print axioms nontrivial
end LeanMathProofs.Range0951_1000.N0974
