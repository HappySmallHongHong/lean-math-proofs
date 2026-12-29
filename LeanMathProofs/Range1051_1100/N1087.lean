import Mathlib.Data.Nat.Digits
import Mathlib.Data.List.Permutation
import Mathlib.Tactic
/-! Borislav Lazarov and Albena Vassileva, How Does Age Factor Matter:
A Case Study, Mathematics Competitions 30(1) (2017), ChH 2015 Q15, p20.
https://www.wfnmc.org/Journal%202017%201.pdf#page=25 .
Complete classification of decimal integers with digit sum 7 and product 8.
-/
namespace LeanMathProofs.Range1051_1100.N1087

theorem dvd_prod {d:ℕ} {l:List ℕ} (h:d∈l) : d∣l.prod := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.mem_cons] at h
    rw [List.prod_cons]
    rcases h with rfl|h
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h) _

theorem small_digits (l:List ℕ) (hs:l.sum=7) (hp:l.prod=8) :
    ∀ d∈l, d=1∨d=2∨d=4 := by
  intro d hd
  have hdiv := dvd_prod hd
  rw [hp] at hdiv
  have hle : d≤7 := (List.le_sum_of_mem hd).trans_eq hs
  interval_cases d <;> norm_num at hdiv ⊢

theorem counts (l:List ℕ) (h:∀ d∈l,d=1∨d=2∨d=4) :
    l.sum=l.count 1+2*l.count 2+4*l.count 4 ∧
    l.prod=2^(l.count 2+2*l.count 4) := by
  induction l with
  | nil => decide
  | cons a l ih =>
    have ha:=h a (by simp)
    obtain ⟨hs,hp⟩:=ih (fun d hd=>h d (by simp [hd]))
    rcases ha with rfl|rfl|rfl <;>
      simp [List.count_cons,hs,hp,pow_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;>
      first | (constructor <;> ring) | ring

theorem perm_forms (l:List ℕ) (hs:l.sum=7) (hp:l.prod=8) :
    l.Perm [1,2,4] ∨ l.Perm [1,2,2,2] := by
  have hsmall:=small_digits l hs hp
  obtain ⟨h1,h2⟩:=counts l hsmall
  rw [hs] at h1
  rw [hp,show (8:ℕ)=2^3 by decide] at h2
  have h3 : l.count 2+2*l.count 4=3 :=
    (pow_right_injective₀ (by decide : (0:ℕ)<2) (by decide : (2:ℕ)≠1)) h2.symm
  have hcases : (l.count 1=1 ∧ l.count 2=1 ∧ l.count 4=1) ∨
      (l.count 1=1 ∧ l.count 2=3 ∧ l.count 4=0) := by omega
  have hz (d:ℕ) (ha:d≠1) (hb:d≠2) (hc:d≠4) : l.count d=0 := by
    apply List.count_eq_zero.mpr
    intro hm
    rcases hsmall d hm with he|he|he <;> contradiction
  rcases hcases with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩
  · left
    apply List.perm_iff_count.mpr
    intro d
    by_cases hda:d=1
    · subst d; exact ha
    by_cases hdb:d=2
    · subst d; exact hb
    by_cases hdc:d=4
    · subst d; exact hc
    rw [hz d hda hdb hdc]
    symm
    apply List.count_eq_zero.mpr
    simp [hda,hdb,hdc]
  · right
    apply List.perm_iff_count.mpr
    intro d
    by_cases hda:d=1
    · subst d; exact ha
    by_cases hdb:d=2
    · subst d; exact hb
    by_cases hdc:d=4
    · subst d; exact hc
    rw [hz d hda hdb hdc]
    symm
    apply List.count_eq_zero.mpr
    simp [hda,hdb,hdc]

def answers : Finset ℕ := {124,142,214,241,412,421,1222,2122,2212,2221}
theorem enumeration : (([1,2,4].permutations'++[1,2,2,2].permutations').map
    (Nat.ofDigits 10)).toFinset=answers := by decide +kernel

theorem classification (n:ℕ) :
    (Nat.digits 10 n).sum=7 ∧ (Nat.digits 10 n).prod=8 ↔ n∈answers := by
  constructor
  · rintro ⟨hs,hp⟩
    have h := perm_forms (Nat.digits 10 n) hs hp
    rw [←enumeration,List.mem_toFinset,List.mem_map]
    refine ⟨Nat.digits 10 n,?_,Nat.ofDigits_digits _ _⟩
    rw [List.mem_append,List.mem_permutations',List.mem_permutations']
    exact h
  · intro hn
    simp [answers] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [Nat.digits_def']

theorem card_answers : answers.card=10 := by decide
#print axioms dvd_prod
#print axioms small_digits
#print axioms counts
#print axioms perm_forms
#print axioms enumeration
#print axioms classification
#print axioms card_answers
end LeanMathProofs.Range1051_1100.N1087
