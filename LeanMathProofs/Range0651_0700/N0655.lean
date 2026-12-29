import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2018/2018FermatContest.pdf#page=5
Q24. Independent uniform assignments of 4 green, 3 red, 2 blue and
1 yellow distinguishable pucks into each color's 3 buckets. Every
assignment equally likely. The largest green bucket must be unique,
and exceed every bucket of every other color. Slice by its count k,
which is 2,3,4. Prove finite product counts and disjointness. -/
namespace LeanMathProofs.Range0651_0700.N0655
abbrev Assign (n : ℕ) := Fin n → Fin 3
abbrev Trial := Assign 4 × Assign 3 × Assign 2 × Assign 1
def occ {n : ℕ} (a : Assign n) (b : Fin 3) : ℕ :=
  (Finset.univ.filter (fun i => a i=b)).card
def green (k : ℕ) : Finset (Assign 4) :=
  Finset.univ.filter (fun a => ∃ b : Fin 3, occ a b=k ∧ ∀ j : Fin 3, j≠b → occ a j<k)
def small (n k : ℕ) : Finset (Assign n) :=
  Finset.univ.filter (fun a => ∀ j : Fin 3, occ a j<k)
def group (k : ℕ) : Finset Trial :=
  (green k).product ((small 3 k).product ((small 2 k).product (small 1 k)))
def successful : Finset Trial := group 2 ∪ group 3 ∪ group 4
def event (p : Trial) : Prop :=
  ∃ b : Fin 3, (∀ j : Fin 3, j≠b → occ p.1 j<occ p.1 b) ∧
    (∀ j : Fin 3, occ p.2.1 j<occ p.1 b) ∧
    (∀ j : Fin 3, occ p.2.2.1 j<occ p.1 b) ∧
    (∀ j : Fin 3, occ p.2.2.2 j<occ p.1 b)
theorem mem_group (k : ℕ) (p : Trial) :
    p∈group k ↔
    (∃ b : Fin 3, occ p.1 b=k ∧ ∀ j : Fin 3, j≠b → occ p.1 j<k) ∧
    (∀ j : Fin 3, occ p.2.1 j<k) ∧ (∀ j : Fin 3, occ p.2.2.1 j<k) ∧
    (∀ j : Fin 3, occ p.2.2.2 j<k) := by
  simp [group,green,small]
theorem group_disjoint (k l : ℕ) (h : k≠l) : Disjoint (group k) (group l) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨⟨b,hb,hb'⟩,_,_,_⟩:=(mem_group k p).mp hp
  obtain ⟨⟨c,hc,hc'⟩,_,_,_⟩:=(mem_group l p).mp hq
  by_cases he : b=c
  · subst c
    omega
  · have h1 := hb' c (Ne.symm he)
    have h2 := hc' b he
    omega
theorem occ_bound {n : ℕ} (a : Assign n) (b : Fin 3) : occ a b≤n := by
  unfold occ
  simpa using Finset.card_le_univ (Finset.univ.filter (fun i => a i=b))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem green_large (a : Assign 4) : ∃ b : Fin 3, 2≤occ a b := by
  have H : ∀ a : Assign 4, ∃ b : Fin 3, 2≤occ a b := by decide
  exact H a
theorem membership (p : Trial) : p∈successful ↔ event p := by
  simp only [successful,Finset.mem_union,mem_group,event]
  constructor
  · rintro ((⟨⟨b,hb,hh⟩,r,bl,y⟩|⟨⟨b,hb,hh⟩,r,bl,y⟩)|⟨⟨b,hb,hh⟩,r,bl,y⟩) <;>
      exact ⟨b,by simpa [hb] using hh,by simpa [hb] using r,by simpa [hb] using bl,by simpa [hb] using y⟩
  · rintro ⟨b,hb,hr,hbl,hy⟩
    obtain ⟨c,hc⟩:=green_large p.1
    have hmin : 2≤occ p.1 b := by
      by_cases he : c=b
      · simpa [he] using hc
      · have := hb c he
        omega
    have hmax := occ_bound p.1 b
    have hs : occ p.1 b=2 ∨ occ p.1 b=3 ∨ occ p.1 b=4 := by omega
    rcases hs with h|h|h
    · exact Or.inl (Or.inl ⟨⟨b,h,by simpa [h] using hb⟩,by simpa [h] using hr,by simpa [h] using hbl,by simpa [h] using hy⟩)
    · exact Or.inl (Or.inr ⟨⟨b,h,by simpa [h] using hb⟩,by simpa [h] using hr,by simpa [h] using hbl,by simpa [h] using hy⟩)
    · exact Or.inr ⟨⟨b,h,by simpa [h] using hb⟩,by simpa [h] using hr,by simpa [h] using hbl,by simpa [h] using hy⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem colored_counts :
    (green 2).card=36 ∧ (green 3).card=24 ∧ (green 4).card=3 ∧
    (small 3 2).card=6 ∧ (small 3 3).card=24 ∧ (small 3 4).card=27 ∧
    (small 2 2).card=6 ∧ (small 2 3).card=9 ∧ (small 2 4).card=9 ∧
    (small 1 2).card=3 ∧ (small 1 3).card=3 ∧ (small 1 4).card=3 := by decide
theorem count : successful.card=21627 := by
  have h23 := group_disjoint 2 3 (by decide)
  have h24 := group_disjoint 2 4 (by decide)
  have h34 := group_disjoint 3 4 (by decide)
  have hd : Disjoint (group 2 ∪ group 3) (group 4) := by
    rw [Finset.disjoint_union_left]
    exact ⟨h24,h34⟩
  rw [successful,Finset.card_union_of_disjoint hd,Finset.card_union_of_disjoint h23]
  obtain ⟨g2,g3,g4,r2,r3,r4,b2,b3,b4,y2,y3,y4⟩:=colored_counts
  simp [group,Finset.card_product,g2,g3,g4,r2,r3,r4,b2,b3,b4,y2,y3,y4]
theorem sample_count : (Finset.univ : Finset Trial).card=59049 := by
  simp only [Finset.card_univ,Trial,Fintype.card_prod]
  have h4 : Fintype.card (Assign 4)=81 := by decide
  have h3 : Fintype.card (Assign 3)=27 := by decide
  have h2 : Fintype.card (Assign 2)=9 := by decide
  have h1 : Fintype.card (Assign 1)=3 := by decide
  rw [h4,h3,h2,h1]
theorem probability : (successful.card:ℚ)/(Finset.univ : Finset Trial).card=89/243 := by
  rw [count,sample_count]
  norm_num
#print axioms mem_group
#print axioms group_disjoint
#print axioms occ_bound
#print axioms green_large
#print axioms membership
#print axioms colored_counts
#print axioms count
#print axioms sample_count
#print axioms probability
end LeanMathProofs.Range0651_0700.N0655
