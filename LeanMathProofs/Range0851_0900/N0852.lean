import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-! R. Duncan Luce, Luce's choice axiom, Scholarpedia (2008), original
author's restatement of Individual Choice Behavior (1959), Eq.(1) part
(1), Eq.(4): https://scholarpedia.org/article/Luce%27s_choice_axiom
Finite universe, strictly positive choice probabilities (imperfect
discrimination; zero-probability exclusion clause is vacuous).
Part (1) on singleton events implies its subset form by summation.
We prove ratio-scale representation and construct every positive-weight
model; also uniqueness up to positive factor.
-/
open scoped BigOperators
namespace LeanMathProofs.Range0851_0900.N0852
structure Choice (A : Type*) [DecidableEq A] [Fintype A] where
  p : Finset A → A → ℝ
  positive : ∀ s a, a∈s → 0<p s a
  outside : ∀ s a, a∉s → p s a=0
  sumOne : ∀ s, s.Nonempty → ∑ a∈s,p s a=1
  axiom1 : ∀ s t a, a∈s → s⊆t → p t a=p s a*(∑ b∈s,p t b)

variable {A : Type*} [DecidableEq A] [Fintype A]
theorem subsetAxiom (C : Choice A) (r s t : Finset A) (hrs : r⊆s) (hst : s⊆t) :
    (∑ a∈r,C.p t a)=(∑ a∈r,C.p s a)*(∑ b∈s,C.p t b) := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun a ha => C.axiom1 s t a (hrs ha) hst)

theorem representation (C : Choice A) (s : Finset A) (a : A) (ha : a∈s) :
    C.p s a=C.p Finset.univ a/(∑ b∈s,C.p Finset.univ b) := by
  have hsum : 0 < ∑ b∈s,C.p Finset.univ b :=
    Finset.sum_pos (fun b _ => C.positive _ _ (Finset.mem_univ _)) ⟨a,ha⟩
  apply (eq_div_iff hsum.ne').mpr
  exact (C.axiom1 s Finset.univ a ha (Finset.subset_univ _)).symm

noncomputable def weighted (w : A→ℝ) (hw : ∀ a, 0<w a) : Choice A where
  p s a := if a∈s then w a/(∑ b∈s,w b) else 0
  positive := by
    intro s a ha
    rw [if_pos ha]
    exact div_pos (hw a) (Finset.sum_pos (fun b _ => hw b) ⟨a,ha⟩)
  outside := by intro s a ha; rw [if_neg ha]
  sumOne := by
    intro s hs
    have e : (∑ a∈s, if a∈s then w a/(∑ b∈s,w b) else 0) =
        ∑ a∈s,w a/(∑ b∈s,w b) := Finset.sum_congr rfl (fun _ ha => if_pos ha)
    rw [e,← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun a _ => hw a) hs).ne'
  axiom1 := by
    intro s t a ha hst
    have hs : 0 < ∑ b∈s,w b := Finset.sum_pos (fun b _ => hw b) ⟨a,ha⟩
    have ht : 0 < ∑ b∈t,w b := Finset.sum_pos (fun b _ => hw b) ⟨a,hst ha⟩
    rw [if_pos ha,if_pos (hst ha)]
    have e : (∑ b∈s,if b∈t then w b/(∑ c∈t,w c) else 0) =
        ∑ b∈s,w b/(∑ c∈t,w c) := Finset.sum_congr rfl (fun _ hb => if_pos (hst hb))
    rw [e,← Finset.sum_div]
    field_simp [hs.ne',ht.ne']

theorem ratios (C : Choice A) (s : Finset A) (a b : A) (ha : a∈s) (hb : b∈s) :
    C.p s a * C.p Finset.univ b = C.p s b * C.p Finset.univ a := by
  rw [representation C s a ha,representation C s b hb]
  ring

theorem uniqueScale [Nonempty A] (C : Choice A) (w : A→ℝ) (hw : ∀ a, 0<w a)
    (H : ∀ s a, a∈s → C.p s a=w a/(∑ b∈s,w b)) :
    ∃ k>0, ∀ a, w a=k*C.p Finset.univ a := by
  let k := ∑ b : A,w b
  have hk : 0<k := Finset.sum_pos (fun a _ => hw a) Finset.univ_nonempty
  refine ⟨k,hk,?_⟩
  intro a
  rw [H _ _ (Finset.mem_univ a)]
  change w a = k*(w a/k)
  field_simp [hk.ne']

noncomputable def model : Choice Bool := weighted (fun b => if b then 2 else 1) (by intro b; cases b <;> norm_num)
theorem concrete : model.p {false,true} true=2/3 := by norm_num [model,weighted]

#print axioms subsetAxiom
#print axioms representation
#print axioms weighted
#print axioms ratios
#print axioms uniqueScale
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0851_0900.N0852
