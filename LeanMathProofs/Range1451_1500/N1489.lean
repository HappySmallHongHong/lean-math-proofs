import Mathlib
namespace LeanMathProofs.Range1451_1500.N1489
open scoped BigOperators
-- Czap Lemma2.1 p65: along an even Euler circuit, alternate edge colors.
-- A circuit represented by its cyclic sequence of visited vertices; each
-- occurrence contributes both incoming and outgoing incidence (loops count twice).
variable (N : ℕ) [NeZero N]
def evenIndex (i : ZMod N) : Prop := i.val%2=0
noncomputable def degreeColor {V : Type*} [DecidableEq V] (x : ZMod N→V) (v : V) (c : Bool) : ℕ :=
  ∑ i, if (i.val%2=0) = (c=true) then
    (if x i=v then 1 else 0)+(if x (i+1)=v then 1 else 0)
  else 0

theorem parity_flip (hN : N%2=0) (i : ZMod N) :
    ((i+1).val%2=0) ↔ ¬(i.val%2=0) := by
  have hp : 0<N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN2 : 1<N := by omega
  rw [ZMod.val_add,ZMod.val_one'' hN2.ne']
  have hh := ZMod.val_lt i
  by_cases H : i.val+1<N
  · rw [Nat.mod_eq_of_lt H];omega
  · have He : i.val+1=N := by omega
    rw [He,Nat.mod_self];omega

theorem equal_incident_colors {V : Type*} [DecidableEq V] (hN : N%2=0)
    (x : ZMod N→V) (v : V) :
    degreeColor N x v true=degreeColor N x v false := by
  classical
  unfold degreeColor
  simp only [Bool.true_eq,eq_true, Bool.false_eq_true,eq_false]
  simp only [eq_iff_iff, iff_true, iff_false]
  simp_rw [ite_add_zero]
  -- split sums, reindex incoming counts under cyclic successor.
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  have h1 :
      (∑ i : ZMod N, if i.val%2=0 then (if x (i+1)=v then 1 else 0) else 0) =
      ∑ i : ZMod N, if ¬i.val%2=0 then (if x i=v then 1 else 0) else 0 := by
    apply Fintype.sum_equiv (Equiv.addRight (1:ZMod N))
    intro i
    simp only [Equiv.coe_addRight]
    by_cases h : i.val%2=0
    · have hn : ¬(i+1).val%2=0 := by intro hh;exact ((parity_flip N hN i).mp hh) h
      simp [h,hn]
    · have hn := (parity_flip N hN i).mpr h
      simp [h,hn]
  have h2 :
      (∑ i : ZMod N, if ¬i.val%2=0 then (if x (i+1)=v then 1 else 0) else 0) =
      ∑ i : ZMod N, if i.val%2=0 then (if x i=v then 1 else 0) else 0 := by
    apply Fintype.sum_equiv (Equiv.addRight (1:ZMod N))
    intro i
    simp only [Equiv.coe_addRight]
    by_cases h : i.val%2=0
    · have hn : ¬(i+1).val%2=0 := by intro hh;exact ((parity_flip N hN i).mp hh) h
      simp [h,hn]
    · have hn := (parity_flip N hN i).mpr h
      simp [h,hn]
  rw [h1,h2]
  omega
#print axioms parity_flip
#print axioms equal_incident_colors
end LeanMathProofs.Range1451_1500.N1489
