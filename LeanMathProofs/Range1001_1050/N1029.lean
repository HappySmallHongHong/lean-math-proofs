import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic
/-! Henning, Signed total domination in graphs, Discrete Math 278 (2004),
DOI 10.1016/j.disc.2003.06.002. A signed total dominating function values
±1, with open-neighborhood sum at least one. Derive the regular-graph
double-counting lower bound, exact complete-graph characterization and
a nonconstant K4 model. -/
namespace LeanMathProofs.Range1001_1050.N1029
open Finset BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
def weight (f : V→ℤ) := ∑ x, f x
def neighborhood (R : V→V→Bool) (f : V→ℤ) (v : V) :=
  ∑ w, if R v w then f w else 0
def degree (R : V→V→Bool) (v : V) : ℤ :=
  ∑ w, if R v w then 1 else 0
structure Laws (R : V→V→Bool) (f : V→ℤ) : Prop where
  symmetric : ∀ v w,R v w=R w v
  loopless : ∀ v,R v v=false
  signed : ∀ v,f v=1 ∨ f v= -1
  localBound : ∀ v,1≤neighborhood R f v
omit [DecidableEq V] in
theorem regularBound {R : V→V→Bool} {f : V→ℤ} (H : Laws R f) (d : ℤ)
    (reg : ∀ v,degree R v=d) : (Fintype.card V : ℤ) ≤ d*weight f := by
  have h := sum_le_sum (fun v (_ : v∈univ) => H.localBound v)
  have Q : (∑ v, neighborhood R f v) = d*weight f := by
    unfold neighborhood weight
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro w _
    calc
      (∑ v, if R v w then f w else 0) =
          ∑ v, (if R w v then (1:ℤ) else 0)*f w := by
        apply sum_congr rfl
        intro v _
        rw [H.symmetric v w]
        split <;> simp_all
      _ = degree R w * f w := by rw [degree,sum_mul]
      _ = d*f w := by rw [reg]
  rw [Q] at h
  simpa using h
def complete (v w : V) : Bool := decide (v≠w)
theorem completeNeighborhood (f : V→ℤ) (v : V) :
    neighborhood complete f v=weight f-f v := by
  classical
  unfold neighborhood complete weight
  have H : (∑ w : V, if decide (v≠w) then f w else 0) =
      ∑ w∈univ.erase v, f w := by
    rw [← Finset.sum_filter]
    congr 1
    ext w
    simp [ne_comm]
  rw [H]
  have h := sum_erase_add (s:=univ) f (mem_univ v)
  omega
theorem completeIff (f : V→ℤ) [Nonempty V] (signed : ∀ v,f v=1 ∨ f v= -1) :
    Laws complete f ↔ 2≤weight f := by
  constructor
  · intro h
    by_contra hh
    have hnone : ∀ v, f v= -1 := by
      intro v
      rcases signed v with e|e
      · have L:=h.localBound v
        rw [completeNeighborhood,e] at L
        omega
      · exact e
    have W : weight f≤0 := by
      apply sum_nonpos
      intro v _
      rw [hnone]
      norm_num
    obtain ⟨v⟩:=‹Nonempty V›
    have L:=h.localBound v
    rw [completeNeighborhood,hnone] at L
    have Wneg : weight f < 0 := by
      unfold weight
      simp [hnone]
      exact Fintype.card_pos
    omega
  · intro h
    refine ⟨?_,?_,signed,?_⟩
    · intro v w
      simp [complete,ne_comm]
    · intro v
      simp [complete]
    · intro v
      rw [completeNeighborhood]
      rcases signed v with e|e <;> omega
def vals (v : Fin 4) : ℤ := if v=0 then -1 else 1
theorem model : Laws complete vals := by
  apply (completeIff vals (by decide)).mpr
  decide
#print axioms regularBound
#print axioms completeNeighborhood
#print axioms completeIff
#print axioms model
end LeanMathProofs.Range1001_1050.N1029
