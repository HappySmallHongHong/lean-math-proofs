import Mathlib.Data.Nat.Digits
import Mathlib.Tactic
/-! Andy Liu, Mathematics Competitions 34(1) (2021), Spring2020 P1 p105,
https://www.wfnmc.org/Journal%202021%201.pdf#page=107 .
Tour41 Junior A-level P1: a positive multiple of 2020 with equal decimal
digit multiplicities. Stronger: every positive common multiplicity is attained.
-/
namespace LeanMathProofs.Range1051_1100.N1096
def block : List ℕ := [0,6,9,8,4,5,7,3,2,1]
def word : ℕ → List ℕ
  | 0 => []
  | n+1 => block ++ word n

theorem word_dvd (n:ℕ) : 2020 ∣ Nat.ofDigits 10 (word n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [word,Nat.ofDigits_append]
    exact dvd_add (by decide) (dvd_mul_of_dvd_right ih _)

theorem word_count (n d:ℕ) (hd:d<10) : (word n).count d=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [word,List.count_append,ih,show block.count d=1 by interval_cases d <;> decide]
    omega

theorem word_digits (n:ℕ) : Nat.digits 10 (Nat.ofDigits 10 (word n))=word n := by
  apply Nat.digits_ofDigits 10 (by decide)
  · intro d hd
    induction n with
    | zero => simp [word] at hd
    | succ n ih =>
      rw [word,List.mem_append] at hd
      rcases hd with hd|hd
      · simp [block] at hd; omega
      · exact ih hd
  · have last (n:ℕ) : ∀ h : word n≠[], (word n).getLast h=1 := by
      induction n with
      | zero => intro h; exact False.elim (h rfl)
      | succ n ih =>
        intro h
        by_cases hn : word n=[]
        · simp [word,hn,block]
        · change (block++word n).getLast _=1
          rw [List.getLast_append_of_right_ne_nil block (word n) hn]
          exact ih hn
    intro h
    rw [last n h]
    decide

theorem all_multiplicities (n:ℕ) (hn:0<n) :
    ∃ x:ℕ, 0<x ∧ 2020∣x ∧ ∀ d<10, (Nat.digits 10 x).count d=n := by
  refine ⟨Nat.ofDigits 10 (word n),?_,word_dvd n,?_⟩
  · by_contra! hz
    have hz' : Nat.ofDigits 10 (word n)=0 := by omega
    have hh:=word_digits n
    rw [hz'] at hh
    have hcnt:=word_count n 0 (by decide)
    rw [←hh] at hcnt
    simp [Nat.digits] at hcnt
    omega
  · intro d hd; rw [word_digits]; exact word_count n d hd
#print axioms word_dvd
#print axioms word_count
#print axioms word_digits
#print axioms all_multiplicities
end LeanMathProofs.Range1051_1100.N1096
