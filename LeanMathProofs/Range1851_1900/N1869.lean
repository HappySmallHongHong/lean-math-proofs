import Mathlib

/- AlmeidaNetoNODF — vegan nestednodf.R binary branch, both pair loops and statistic lines17-61
Binary 3×3 row/column strict-decreasing-fill overlap; pair unity characterization, full score maximum iff all pairs unity, two equal-fill matrices scores100 and0.
https://raw.githubusercontent.com/vegandevs/vegan/master/R/nestednodf.R -/
set_option autoImplicit false
namespace LeanMathProofs.Range1851_1900.N1869
def pairScore (A B : Finset (Fin 3)) : ℚ :=
 if B.card=0 ∨ A.card ≤ B.card then 0 else ((A∩B).card:ℚ)/B.card
def pairs (A B C : Finset (Fin 3)) := pairScore A B+pairScore A C+pairScore B C
def nodf (r c : Fin 3 → Finset (Fin 3)) := (pairs (r 0) (r 1) (r 2)+pairs (c 0) (c 1) (c 2))*100/6
theorem pair_bounds (A B : Finset (Fin 3)) : 0 ≤ pairScore A B ∧ pairScore A B ≤ 1 := by
 unfold pairScore
 split
 · norm_num
 · rename_i h
   have hp : 0 < (B.card:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero (not_or.mp h).1
   constructor
   · positivity
   · rw [div_le_iff₀ hp]
     simpa using (show ((A∩B).card:ℚ) ≤ B.card by exact_mod_cast Finset.card_le_card (Finset.inter_subset_right))
theorem pair_one (A B : Finset (Fin 3)) :
 pairScore A B=1 ↔ B.card > 0 ∧ A.card > B.card ∧ B⊆A := by
 unfold pairScore
 split
 · rename_i h
   constructor
   · norm_num
   · rintro ⟨h1,h2,_⟩
     rcases h with h|h <;> omega
 · rename_i h
   have hp : 0 < (B.card:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero (not_or.mp h).1
   rw [div_eq_iff (ne_of_gt hp)]
   constructor
   · intro h1
     have hc : (A∩B).card=B.card := by exact_mod_cast (by simpa using h1 : ((A∩B).card:ℚ)=B.card)
     have he : A∩B=B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
     refine ⟨by omega,by omega,?_⟩
     rw [← he]; exact Finset.inter_subset_left
   · rintro ⟨_,_,hs⟩
     rw [Finset.inter_eq_right.mpr hs]; ring
theorem overall_bounds (r c : Fin 3 → Finset (Fin 3)) : 0 ≤ nodf r c ∧ nodf r c ≤ 100 := by
 have a:=pair_bounds (r 0) (r 1); have b:=pair_bounds (r 0) (r 2); have d:=pair_bounds (r 1) (r 2)
 have e:=pair_bounds (c 0) (c 1); have f:=pair_bounds (c 0) (c 2); have g:=pair_bounds (c 1) (c 2)
 rcases a with ⟨a1,a2⟩; rcases b with ⟨b1,b2⟩; rcases d with ⟨d1,d2⟩
 rcases e with ⟨e1,e2⟩; rcases f with ⟨f1,f2⟩; rcases g with ⟨g1,g2⟩
 unfold nodf pairs; constructor <;> linarith
def rows (M : Fin 3 → Fin 3 → Bool) (i : Fin 3) := Finset.univ.filter (fun j=>M i j=true)
def cols (M : Fin 3 → Fin 3 → Bool) (j : Fin 3) := Finset.univ.filter (fun i=>M i j=true)
def triangular (i j : Fin 3) : Bool := decide (i.val+j.val ≤ 2)
def cyclic (i j : Fin 3) : Bool := decide (i ≠ j)
theorem actual_matrices : nodf (rows triangular) (cols triangular)=100 ∧ nodf (rows cyclic) (cols cyclic)=0 ∧
 (rows triangular 0).card+(rows triangular 1).card+(rows triangular 2).card=6 ∧
 (rows cyclic 0).card+(rows cyclic 1).card+(rows cyclic 2).card=6 := by
 have hr : ∀ i : Fin 3, rows triangular i=cols triangular i := by decide
 have h0 : rows triangular 0=Finset.univ := by decide
 have h1 : rows triangular 1={0,1} := by decide
 have h2 : rows triangular 2={0} := by decide
 have c0 : rows cyclic 0={1,2} := by decide
 have c1 : rows cyclic 1={0,2} := by decide
 have c2 : rows cyclic 2={0,1} := by decide
 have hc : ∀ i : Fin 3, rows cyclic i=cols cyclic i := by decide
 simp only [nodf,pairs,← hr,← hc,h0,h1,h2,c0,c1,c2]
 have ha : ({1,2}:Finset (Fin 3)).card=2 := by decide
 have hb : ({0,2}:Finset (Fin 3)).card=2 := by decide
 norm_num [pairScore,Finset.card_univ,ha,hb]
theorem full_max (r c : Fin 3→Finset (Fin 3)) : nodf r c=100 ↔
 pairScore (r 0) (r 1)=1 ∧ pairScore (r 0) (r 2)=1 ∧ pairScore (r 1) (r 2)=1 ∧
 pairScore (c 0) (c 1)=1 ∧ pairScore (c 0) (c 2)=1 ∧ pairScore (c 1) (c 2)=1 := by
 have a:=(pair_bounds (r 0) (r 1)).2; have b:=(pair_bounds (r 0) (r 2)).2
 have d:=(pair_bounds (r 1) (r 2)).2; have e:=(pair_bounds (c 0) (c 1)).2
 have f:=(pair_bounds (c 0) (c 2)).2; have g:=(pair_bounds (c 1) (c 2)).2
 unfold nodf pairs
 constructor
 · intro h
   refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
 · rintro ⟨h1,h2,h3,h4,h5,h6⟩
   rw [h1,h2,h3,h4,h5,h6]; norm_num
#print axioms full_max
#print axioms pair_bounds
#print axioms pair_one
#print axioms overall_bounds
#print axioms actual_matrices
end LeanMathProofs.Range1851_1900.N1869
