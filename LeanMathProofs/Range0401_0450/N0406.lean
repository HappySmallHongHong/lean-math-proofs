import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# CIMC 2020 A6
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2020/2020CIMC.html
There are 90 players, each pair plays once. Use a rational score matrix:
diagonal 0, each entry 0,1/2,1, and complementary off-diagonal pair
scores sum to 1. A high scorer has total at least 54.
If k players are high, their mutual games contribute k(k−1)/2, and
games against others contribute at most k(90−k). Thus k≤71.
A witness gives top 71 wins against all other 19, and ties within each
group. Every high player earns 35+19=54.
-/
namespace LeanMathProofs.Range0401_0450.N0406
open Finset
open scoped BigOperators
abbrev Player := Fin 90
def Valid (s : Player → Player → ℚ) : Prop :=
  (∀ i, s i i=0) ∧ (∀ i j, s i j=0 ∨ s i j=1/2 ∨ s i j=1) ∧
  (∀ i j, i≠j → s i j+s j i=1)
def total (s : Player → Player → ℚ) (i : Player) : ℚ := ∑ j, s i j
def high (s : Player → Player → ℚ) : Finset Player :=
  Finset.univ.filter fun i => 54≤total s i

theorem upper_bound (s : Player → Player → ℚ) (h : Valid s) :
    (high s).card≤71 := by
  rcases h with ⟨hdiag,hval,hpair⟩
  let S := high s
  let k := S.card
  have hk90 : k≤90 := by
    have hh := Finset.card_le_card (Finset.subset_univ S)
    simpa [k] using hh
  have hrow (i : Player) (hi : i∈S) :
      (∑ j∈S, (s i j+s j i))=(k:ℚ)-1 := by
    calc
      _ = (∑ j∈S.erase i, (s i j+s j i))+(s i i+s i i) :=
        (Finset.sum_erase_add S (fun j => s i j+s j i) hi).symm
      _ = ((S.erase i).card:ℚ) := by
        rw [hdiag,zero_add,add_zero]
        calc
          _ = ∑ j∈S.erase i, (1:ℚ) := by
            apply Finset.sum_congr rfl
            intro j hj
            exact hpair i j (Finset.ne_of_mem_erase hj).symm
          _ = _ := by simp [nsmul_eq_mul]
      _ = _ := by
        rw [Finset.card_erase_of_mem hi,Nat.cast_sub (Finset.one_le_card.mpr ⟨i,hi⟩)]
        norm_num [k]
  have hdouble :
      (∑ i∈S, ∑ j∈S, (s i j+s j i))=(k:ℚ)*((k:ℚ)-1) := by
    calc
      _ = ∑ i∈S, ((k:ℚ)-1) := Finset.sum_congr rfl hrow
      _ = _ := by simp [k,nsmul_eq_mul]; ring
  have hswap : (∑ i∈S, ∑ j∈S, s j i)=(∑ i∈S, ∑ j∈S,s i j) := Finset.sum_comm
  simp_rw [Finset.sum_add_distrib] at hdouble
  rw [hswap] at hdouble
  have hcross : (∑ i∈S, ∑ j∈Finset.univ \ S, s i j) ≤ (k:ℚ)*(90-(k:ℚ)) := by
    calc
      _ ≤ ∑ i∈S, ∑ j∈Finset.univ \ S, (1:ℚ) := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        rcases hval i j with h | h | h <;> rw [h] <;> norm_num
      _ = _ := by
        simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff (Finset.subset_univ S),
          Finset.card_univ,Fintype.card_fin,mul_one]
        rw [Nat.cast_sub hk90]
        simp [k]
  have hsplit (i : Player) :
      total s i=(∑ j∈Finset.univ \ S,s i j)+(∑ j∈S,s i j) :=
    (Finset.sum_sdiff (f := s i) (Finset.subset_univ S)).symm
  have hsum : (∑ i∈S, total s i) =
      (∑ i∈S, ∑ j∈Finset.univ \ S,s i j)+(∑ i∈S, ∑ j∈S,s i j) := by
    simp_rw [hsplit,Finset.sum_add_distrib]
  have hscore : (54:ℚ)*(k:ℚ)≤∑ i∈S,total s i := by
    calc
      _ = ∑ i∈S,(54:ℚ) := by simp [k,nsmul_eq_mul,mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
  rw [hsum] at hscore
  change k≤71
  by_cases hk : k=0
  · rw [hk]; norm_num
  · have hkp : (0:ℚ)<(k:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hprod : (k:ℚ)*((k:ℚ)-71)≤0 := by nlinarith only [hscore,hdouble,hcross]
    have hk' : (k:ℚ)≤71 := by
      by_cases hb : (k:ℚ)≤71
      · exact hb
      · have hn : (71:ℚ)<k := lt_of_not_ge hb
        exact False.elim ((not_lt_of_ge hprod) (mul_pos hkp (sub_pos.mpr hn)))
    exact_mod_cast hk'

def sampleScore (i j : Player) : ℚ :=
  if i=j then 0 else
    if i.val<71 then (if j.val<71 then 1/2 else 1)
    else (if j.val<71 then 0 else 1/2)
theorem sample_valid : Valid sampleScore := by
  refine ⟨?_,?_,?_⟩
  · intro i; simp [sampleScore]
  · intro i j
    unfold sampleScore
    split_ifs <;> norm_num
  · intro i j hn
    have hn' := Ne.symm hn
    by_cases hi : i.val<71 <;> by_cases hj : j.val<71 <;>
      norm_num [sampleScore,hn,hn',hi,hj]

def group : Finset Player := Finset.univ.filter fun i => i.val<71
theorem group_card : group.card=71 := by decide

theorem group_score (i : Player) (hi : i∈group) : total sampleScore i=54 := by
  have hi' : i.val<71 := (Finset.mem_filter.mp hi).2
  have hg : (∑ j∈group,sampleScore i j)=35 := by
    calc
      _ = (∑ j∈group.erase i,sampleScore i j)+sampleScore i i :=
        (Finset.sum_erase_add group (sampleScore i) hi).symm
      _ = ∑ j∈group.erase i,(1/2:ℚ) := by
        rw [show sampleScore i i=0 by simp [sampleScore],add_zero]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_of_mem_erase hj
        have hj'' : j.val<71 := (Finset.mem_filter.mp hj').2
        have hne : i≠j := (Finset.ne_of_mem_erase hj).symm
        simp [sampleScore,hne,hi',hj'']
      _ = _ := by
        rw [Finset.sum_const,Finset.card_erase_of_mem hi,group_card]
        norm_num
  have ho : (∑ j∈Finset.univ \ group,sampleScore i j)=19 := by
    calc
      _ = ∑ j∈Finset.univ \ group,(1:ℚ) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j∉group := (Finset.mem_sdiff.mp hj).2
        have hnot : ¬j.val<71 := by simpa [group] using hj'
        have hne : i≠j := by intro he; exact hj' (he ▸ hi)
        simp [sampleScore,hne,hi',hnot]
      _ = _ := by
        rw [Finset.sum_const,Finset.card_sdiff (Finset.subset_univ group),Finset.card_univ,
          Fintype.card_fin,group_card]
        norm_num
  unfold total
  rw [← Finset.sum_sdiff (f := sampleScore i) (Finset.subset_univ group),ho,hg]
  norm_num

theorem sample_high_count : (high sampleScore).card=71 := by
  have hsub : group⊆high sampleScore := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [group_score i hi]⟩
  have hl := Finset.card_le_card hsub
  rw [group_card] at hl
  exact le_antisymm (upper_bound sampleScore sample_valid) hl

theorem maximum_players : (∃ s,Valid s ∧ (high s).card=71) ∧
    ∀ s,Valid s → (high s).card≤71 :=
  ⟨⟨sampleScore,sample_valid,sample_high_count⟩,upper_bound⟩
#print axioms upper_bound
#print axioms sample_valid
#print axioms group_card
#print axioms group_score
#print axioms sample_high_count
#print axioms maximum_players
end LeanMathProofs.Range0401_0450.N0406
