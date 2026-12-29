import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-! Crux 52(6), p268, MA351. Nine cities, nearest-neighbour visits. -/
namespace LeanMathProofs.Range0151_0200.N0157
open Finset
open scoped BigOperators

theorem solution (d : Fin 9 → Fin 9 → ℝ) (f : Fin 9 → Fin 9)
    (hsym : ∀ i j, d i j=d j i)
    (hnot : ∀ i, f i≠i)
    (hnear : ∀ i j, j≠i → j≠f i → d i (f i)<d i j) :
    ∃ i j : Fin 9, i≠j ∧ f i=f j := by
  classical
  by_contra h
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hn
    exact h ⟨i,j,hn,he⟩
  have hbij := hinj.bijective_of_finite
  let w (i : Fin 9) := d i (f i)
  have hle (i : Fin 9) : w (f i)≤w i := by
    by_cases he : f (f i)=i
    · simp [w,he,hsym]
    · exact le_of_lt (by simpa only [w,hsym (f i) i] using (hnear (f i) i (Ne.symm (hnot i)) (Ne.symm he)))
  have hsum : ∑ i : Fin 9, w (f i) = ∑ i : Fin 9, w i := hbij.sum_comp w
  have hinvol (i : Fin 9) : f (f i)=i := by
    by_contra hne
    have hlt : w (f i)<w i := by
      simpa only [w,hsym (f i) i] using (hnear (f i) i (Ne.symm (hnot i)) (Ne.symm hne))
    have hstrict := Finset.sum_lt_sum (s:=univ) (fun j _ => hle j) ⟨i, mem_univ _, hlt⟩
    rw [hsum] at hstrict
    exact lt_irrefl _ hstrict
  let L : Finset (Fin 9) := univ.filter (fun i => i<f i)
  let R : Finset (Fin 9) := univ.filter (fun i => ¬ i<f i)
  have heq : L.card=R.card := by
    apply Finset.card_bij (fun i _ => f i)
    · intro i hi
      simp only [L,mem_filter,mem_univ,true_and] at hi
      simp [R,hinvol i,hi.le]
    · intro a ha b hb he
      exact hinj he
    · intro j hj
      simp only [R,mem_filter,mem_univ,true_and] at hj
      have hj' : f j<j := lt_of_le_of_ne (le_of_not_gt hj) (hnot j)
      refine ⟨f j, ?_, hinvol j⟩
      simp [L,hinvol j,hj']
  have hcard : L.card+R.card=9 := by
    simpa only [L,R,card_univ,Fintype.card_fin] using
      (Finset.filter_card_add_filter_neg_card_eq_card (s:=(univ : Finset (Fin 9))) (fun i => i<f i))
  omega
end LeanMathProofs.Range0151_0200.N0157
#print axioms LeanMathProofs.Range0151_0200.N0157.solution
