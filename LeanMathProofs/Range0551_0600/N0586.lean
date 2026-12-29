import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace LeanMathProofs.Range0551_0600.N0586
open scoped BigOperators

abbrev Student := Fin 8

def admissible {m : ℕ} (photos : Fin m → Finset Student) : Prop :=
  (∀ p, (photos p).card=2 ∨ (photos p).card=3) ∧
  ∀ i j, i≠j → (∑ p, if i∈photos p ∧ j∈photos p then 1 else 0 : ℕ)=1

private theorem pair_degree {m : ℕ} (photos : Fin m → Finset Student)
    (h : admissible photos) (i : Student) :
    (∑ p, if i∈photos p then (photos p).card-1 else 0)=7 := by
  classical
  have localEq (p : Fin m) :
      (∑ j : Student, (if i≠j ∧ i∈photos p ∧ j∈photos p then 1 else 0 : ℕ)) =
        if i∈photos p then (photos p).card-1 else 0 := by
    by_cases hi : i∈photos p
    · have hs : (Finset.univ.filter (fun j : Student => i≠j ∧ i∈photos p ∧ j∈photos p))
          = (photos p).erase i := by
        ext j
        simp [hi,ne_comm,and_comm]
      rw [Finset.sum_boole,hs,Finset.card_erase_of_mem hi,if_pos hi]
      rfl
    · simp [hi]
  calc
    (∑ p, if i∈photos p then (photos p).card-1 else 0) =
      ∑ p : Fin m, ∑ j : Student, if i≠j ∧ i∈photos p ∧ j∈photos p then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      exact (localEq p).symm
    _ = ∑ j : Student, ∑ p : Fin m, if i≠j ∧ i∈photos p ∧ j∈photos p then 1 else 0 :=
      Finset.sum_comm
    _ = ∑ j : Student, if i=j then 0 else 1 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i=j
      · simp [hij]
      · simp [hij,h.2 i j hij]
    _ = 7 := by
      have hs : Finset.univ.filter (fun j : Student => ¬ i=j) = Finset.univ.erase i := by
        ext j
        simp [ne_comm]
      simp [Finset.sum_ite,hs,Finset.card_erase_of_mem (Finset.mem_univ i)]

theorem lower_bound {m : ℕ} (photos : Fin m → Finset Student)
    (h : admissible photos) : 12≤m := by
  classical
  let two (i : Student) : ℕ := ∑ p : Fin m, if i∈photos p ∧ (photos p).card=2 then 1 else 0
  let three (i : Student) : ℕ := ∑ p : Fin m, if i∈photos p ∧ (photos p).card=3 then 1 else 0
  let n2 : ℕ := ∑ p : Fin m, if (photos p).card=2 then 1 else 0
  let n3 : ℕ := ∑ p : Fin m, if (photos p).card=3 then 1 else 0
  have hdecomp (i : Student) : two i+2*three i=7 := by
    rw [←pair_degree photos h i]
    simp only [two,three,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hm : i∈photos p
    · rcases h.1 p with hcard|hcard <;> simp [hm,hcard]
    · simp [hm]
  have htwo (i : Student) : 1≤two i := by have hh := hdecomp i; omega
  have hcount2 : (∑ i, two i)=2*n2 := by
    unfold two n2
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h2 : (photos p).card=2
    · have hs : Finset.univ.filter (fun i : Student => i∈photos p) = photos p := by ext i; simp
      simp only [h2,and_true,if_true,Finset.sum_boole,hs]
      rfl
    · simp [h2]
  have hcount3 : (∑ i, three i)=3*n3 := by
    unfold three n3
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h3 : (photos p).card=3
    · have hs : Finset.univ.filter (fun i : Student => i∈photos p) = photos p := by ext i; simp
      simp only [h3,and_true,if_true,Finset.sum_boole,hs]
      rfl
    · simp [h3]
  have h4 : 8≤2*n2 := by
    rw [←hcount2]
    simpa using (Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset Student)) => htwo i))
  have h56 : 2*n2+6*n3=56 := by
    have hsum : (∑ i : Student, (two i+2*three i))=56 := by simp [hdecomp]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,hcount2,hcount3] at hsum
    omega
  have hm : n2+n3=m := by
    unfold n2 n3
    rw [←Finset.sum_add_distrib]
    have hh : (∑ p : Fin m, ((if (photos p).card=2 then 1 else 0)+(if (photos p).card=3 then 1 else 0))) =
        ∑ _ : Fin m, (1:ℕ) := by
      apply Finset.sum_congr rfl
      intro p _
      rcases h.1 p with hcard|hcard <;> simp [hcard]
    rw [hh]; simp
  omega

def examplePhotos (i : Fin 12) : Finset Student :=
  match i.val with
  | 0 => {0,1}
  | 1 => {2,5}
  | 2 => {3,7}
  | 3 => {4,6}
  | 4 => {0,2,7}
  | 5 => {0,3,6}
  | 6 => {0,4,5}
  | 7 => {1,2,6}
  | 8 => {1,3,5}
  | 9 => {1,4,7}
  | 10 => {2,3,4}
  | _ => {5,6,7}

theorem attained : admissible examplePhotos := by
  unfold admissible
  decide +kernel

#print axioms lower_bound
#print axioms attained
end LeanMathProofs.Range0551_0600.N0586
