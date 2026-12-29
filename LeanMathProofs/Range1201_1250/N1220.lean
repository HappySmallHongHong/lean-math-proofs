import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic

/-! Călugăreanu, On unit stable range matrices, Annali dell'Università
di Ferrara 70 (2024), 127–140, Lemma 4 pp.129–130.
DOI 10.1007/s11565-023-00461-w.
Identity has unit stable range one iff every element is a sum of two units.
Use equivalent unitizer condition (u+x)a−1 is a unit. -/
namespace LeanMathProofs.Range1201_1250.N1220

def UnitStable (R : Type*) [Ring R] (a : R) :=
  ∀ x : R, ∃ u : Rˣ, IsUnit (((u:R)+x)*a-1)
def TwoGood (R : Type*) [Ring R] :=
  ∀ x : R, ∃ u v : Rˣ, x=(u:R)+(v:R)

theorem identity_iff {R : Type*} [Ring R] :
    UnitStable R (1:R) ↔ TwoGood R := by
  constructor
  · intro H x
    obtain ⟨u,hu⟩ := H (x+1)
    have h : IsUnit ((u:R)+x) := by
      have E : ((u:R)+(x+1))*1-1=(u:R)+x := by simp; abel
      rwa [E] at hu
    obtain ⟨v,hv⟩ := h
    refine ⟨-u,v,?_⟩
    change x=-(u:R)+(v:R)
    rw [hv]
    abel
  · intro H x
    obtain ⟨u,v,h⟩ := H (x-1)
    refine ⟨-u,?_⟩
    have E : ((↑(-u):R)+x)*1-1=(v:R) := by
      change (-(u:R)+x)*1-1=(v:R)
      calc (-(u:R)+x)*1-1 = -(u:R)+(x-1) := by simp; abel
           _=(v:R) := by rw [h]; abel
    rw [E]
    exact v.isUnit

theorem all_units_iff {R : Type*} [Ring R] :
    (∀ a : Rˣ, UnitStable R (a:R)) ↔ TwoGood R := by
  constructor
  · intro H
    exact identity_iff.mp (by simpa using H 1)
  · intro H a x
    obtain ⟨u,v,h⟩ := H (x-(↑a⁻¹:R))
    refine ⟨-u,?_⟩
    have E : (-(u:R)+x)*(a:R)-1=(v:R)*(a:R) := by
      have H' : -(u:R)+x=(v:R)+(↑a⁻¹:R) := by
        calc -(u:R)+x = -(u:R)+(x-(↑a⁻¹:R))+(↑a⁻¹:R) := by abel
             _ = (v:R)+(↑a⁻¹:R) := by rw [h]; abel
      rw [H',add_mul,Units.inv_mul,add_sub_cancel_right]
    change IsUnit ((-(u:R)+x)*(a:R)-1)
    rw [E]
    exact v.isUnit.mul a.isUnit

#print axioms identity_iff
#print axioms all_units_iff
end LeanMathProofs.Range1201_1250.N1220
