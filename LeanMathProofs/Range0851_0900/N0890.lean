import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! Edwards' scale-invariant association measures on positive 2 by 2 tables.
Source Good and Mittal, The Amalgamation and Geometry of Two-by-Two Contingency Tables,
Annals of Statistics 1987, https://doi.org/10.1214/aos/1176350369 .
Positive row and column scalings characterize dependence on the odds ratio.
We prove the canonical representative, complete invariant and model. -/
namespace LeanMathProofs.Range0851_0900.N0890
structure Table where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ha : 0<a
  hb : 0<b
  hc : 0<c
  hd : 0<d

noncomputable def odds (x : Table) : ℝ := x.a*x.d/(x.b*x.c)
theorem oddsPositive (x : Table) : 0<odds x := div_pos (mul_pos x.ha x.hd) (mul_pos x.hb x.hc)

def scale (x : Table) (r s t u : ℝ) (hr : 0<r) (hs : 0<s) (ht : 0<t) (hu : 0<u) : Table :=
  ⟨r*t*x.a,r*u*x.b,s*t*x.c,s*u*x.d,
    mul_pos (mul_pos hr ht) x.ha,mul_pos (mul_pos hr hu) x.hb,
    mul_pos (mul_pos hs ht) x.hc,mul_pos (mul_pos hs hu) x.hd⟩

theorem oddsScale (x : Table) (r s t u : ℝ) (hr : 0<r) (hs : 0<s) (ht : 0<t) (hu : 0<u) :
    odds (scale x r s t u hr hs ht hu) = odds x := by
  simp only [odds,scale]
  field_simp [hr.ne',hs.ne',ht.ne',hu.ne',x.hb.ne',x.hc.ne']
  ring

def canonical (k : ℝ) (hk : 0<k) : Table :=
  ⟨1,1,1,k,by norm_num,by norm_num,by norm_num,hk⟩

theorem scaleCanonical (x : Table) :
    scale x (1/x.a) (1/x.c) 1 (x.a/x.b) (one_div_pos.mpr x.ha)
      (one_div_pos.mpr x.hc) (by norm_num) (div_pos x.ha x.hb) =
    canonical (odds x) (oddsPositive x) := by
  cases x with
  | mk a b c d ha hb hc hd =>
    simp only [scale,canonical,odds]
    congr 1 <;> field_simp [ha.ne',hb.ne',hc.ne'] ; ring

structure Association where
  score : Table → ℝ
  invariant : ∀ x r s t u hr hs ht hu, score (scale x r s t u hr hs ht hu) = score x

theorem factor (S : Association) (x : Table) :
    S.score x = S.score (canonical (odds x) (oddsPositive x)) := by
  rw [←scaleCanonical]
  symm
  exact S.invariant _ _ _ _ _ _ _ _ _

theorem completeInvariant (x y : Table) :
    (∀ S : Association, S.score x=S.score y) ↔ odds x=odds y := by
  constructor
  · intro h
    exact h ⟨odds,oddsScale⟩
  · intro h S
    rw [factor S x,factor S y]
    congr

noncomputable def yuleQ : Association where
  score x := (odds x-1)/(odds x+1)
  invariant := by intros; rw [oddsScale]

theorem yuleBound (x : Table) : -1<yuleQ.score x ∧ yuleQ.score x<1 := by
  change -1<(odds x-1)/(odds x+1) ∧ (odds x-1)/(odds x+1)<1
  have h := oddsPositive x
  have h' : 0<odds x+1 := by linarith
  constructor
  · apply (lt_div_iff₀ h').2
    linarith
  · apply (div_lt_iff₀ h').2
    linarith

theorem exampleQ : yuleQ.score (canonical 3 (by norm_num))=1/2 := by
  norm_num [yuleQ,canonical,odds]
#print axioms oddsPositive
#print axioms oddsScale
#print axioms scaleCanonical
#print axioms factor
#print axioms completeInvariant
#print axioms yuleQ
#print axioms yuleBound
#print axioms exampleQ
end LeanMathProofs.Range0851_0900.N0890
