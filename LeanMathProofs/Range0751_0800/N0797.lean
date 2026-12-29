import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! Zhang, Axiomatic Characterization of Task Oriented Negotiation, IJCAI
2009, Definition1, Section3 (cost-equivalence and Pareto sets), Theorem1.
https://ijcai.org/proceedings/2009/0069.pdf
Cost-pair quotient of the mixed-deal framework. Monotonicity/subadditivity
of the shared task cost imply max(a,b)≤c≤a+b, lower aggregate cost c,
and all-or-nothing randomization gives the entire segment (t,c−t).
Equivalence axiom is automatic on cost-pair quotient; IR, PO, NV and
workload balance (distance Eq.2) are explicit.
-/
namespace LeanMathProofs.Range0751_0800.N0797
structure Encounter where
  a : ℝ
  b : ℝ
  c : ℝ
  aNonneg : 0 ≤ a
  bNonneg : 0 ≤ b
  aBound : a ≤ c
  bBound : b ≤ c
  subadd : c ≤ a+b
  feasible : Set (ℝ × ℝ)
  costsNonneg : ∀ d ∈ feasible, 0 ≤ d.1 ∧ 0 ≤ d.2
  lowerBound : ∀ d ∈ feasible, c ≤ d.1+d.2
  segment : ∀ x, 0 ≤ x → x ≤ c → (x,c-x) ∈ feasible

def distance (T : Encounter) (d : ℝ × ℝ) : ℝ := |(d.1-d.2)-(T.a-T.b)|
def dominates (d e : ℝ × ℝ) : Prop :=
  d.1 ≤ e.1 ∧ d.2 ≤ e.2 ∧ (d.1 < e.1 ∨ d.2 < e.2)

structure Solution (T : Encounter) where
  chosen : Set (ℝ × ℝ)
  admissible : chosen ⊆ T.feasible
  individual : ∀ d ∈ chosen, d.1 ≤ T.a ∧ d.2 ≤ T.b
  pareto : ∀ d ∈ chosen, ∀ e ∈ T.feasible, ¬ dominates e d
  nonvacuous : chosen.Nonempty
  workload : ∀ d ∈ chosen, ∀ e ∈ T.feasible, distance T d ≤ distance T e

theorem efficient (T : Encounter) (S : Solution T) (d : ℝ × ℝ) (hd : d ∈ S.chosen) :
    d.1 + d.2 = T.c := by
  have hf := S.admissible hd
  have hlow := T.lowerBound d hf
  have hn := T.costsNonneg d hf
  by_contra h
  have hgt : T.c < d.1+d.2 := lt_of_le_of_ne hlow (Ne.symm h)
  let p := min d.1 T.c
  have hp0 : 0 ≤ p := le_min hn.1 (le_trans T.aNonneg T.aBound)
  have hpC : p ≤ T.c := min_le_right _ _
  have hpD : p ≤ d.1 := min_le_left _ _
  have e := T.segment p hp0 hpC
  have hpd : T.c-p ≤ d.2 := by
    rcases le_total d.1 T.c with h1|h1
    · rw [show p = d.1 from min_eq_left h1]; linarith
    · rw [show p = T.c from min_eq_right h1]; linarith [hn.2]
  have hdom : dominates (p,T.c-p) d := by
    refine ⟨hpD,hpd,?_⟩
    by_contra! hh
    have h1 : d.1 ≤ p := hh.1
    have h2 : d.2 ≤ T.c-p := hh.2
    linarith
  exact S.pareto d hd _ e hdom

theorem uniqueCostPair (T : Encounter) (S : Solution T) (d : ℝ × ℝ)
    (hd : d ∈ S.chosen) :
    d = ((T.c+T.a-T.b)/2,(T.c-T.a+T.b)/2) := by
  let x := (T.c+T.a-T.b)/2
  have hx : 0 ≤ x := by dsimp [x]; linarith [T.bBound,T.aNonneg]
  have hxc : x ≤ T.c := by dsimp [x]; linarith [T.aBound,T.bNonneg]
  have he := T.segment x hx hxc
  have hzero : distance T (x,T.c-x) = 0 := by
    unfold distance x
    simp only
    rw [show (T.c+T.a-T.b)/2-(T.c-(T.c+T.a-T.b)/2)-(T.a-T.b) = 0 by linarith]
    simp
  have hW := S.workload d hd _ he
  rw [hzero] at hW
  have hz := le_antisymm hW (abs_nonneg _)
  have hz' := abs_eq_zero.mp hz
  have hs := efficient T S d hd
  apply Prod.ext <;> dsimp <;> linarith

noncomputable def oneTask : Encounter where
  a := 1
  b := 1
  c := 1
  aNonneg := by norm_num
  bNonneg := by norm_num
  aBound := le_rfl
  bBound := le_rfl
  subadd := by norm_num
  feasible := {d | 0 ≤ d.1 ∧ 0 ≤ d.2 ∧ d.1+d.2 = 1}
  costsNonneg := fun _ h => ⟨h.1,h.2.1⟩
  lowerBound := fun d h => by rw [h.2.2]
  segment := by intro x hx hy; exact ⟨hx,by change 0 ≤ 1-x; linarith,by change x+(1-x)=1; linarith⟩

noncomputable def model : Solution oneTask where
  chosen := {((1/2 : ℝ),(1/2 : ℝ))}
  admissible := by
    intro d h
    have e : d = (1/2,1/2) := h
    rw [e]; norm_num [oneTask]
  individual := by
    intro d h
    have e : d = (1/2,1/2) := h
    rw [e]; norm_num [oneTask]
  pareto := by
    intro d h e he hd
    have e' : d = (1/2,1/2) := h
    rw [e'] at hd
    have hsum := he.2.2
    rcases hd.2.2 with hl|hr <;> linarith [hd.1,hd.2.1]
  nonvacuous := ⟨_,rfl⟩
  workload := by
    intro d h e he
    have e' : d = (1/2,1/2) := h
    rw [e']
    norm_num [distance,oneTask]

theorem concrete : ((1/2 : ℝ),(1/2 : ℝ)) ∈ model.chosen := rfl
#print axioms efficient
#print axioms uniqueCostPair
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0751_0800.N0797
