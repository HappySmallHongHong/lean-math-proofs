import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Crux 52(4), p.162, MA368. Number of unordered AP triples in [2m]
is m(m-1), and the probability is 3/(2(2m-1)). -/
namespace LeanMathProofs.Range0151_0200.N0159
open Finset

def APs (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((range (2*m)) ×ˢ ((range (2*m)) ×ˢ (range (2*m)))).filter
    (fun p => p.1<p.2.1 ∧ p.2.1<p.2.2 ∧ p.1+p.2.2=2*p.2.1)

def enc (p : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if p.1<p.2 then (2*p.1,p.1+p.2,2*p.2)
  else (2*p.2+1,p.1+p.2+1,2*p.1+1)

theorem count (m : ℕ) : (APs m).card=m*(m-1) := by
  have he : ((range m).offDiag).card = (APs m).card := by
    apply Finset.card_bij (fun p _ => enc p)
    · rintro ⟨i,j⟩ hp
      simp [mem_offDiag] at hp
      simp [APs,enc]
      split_ifs <;> simp only [Prod.fst,Prod.snd] <;> omega
    · rintro ⟨i,j⟩ hp ⟨k,l⟩ hq he
      simp [mem_offDiag] at hp hq
      simp only [enc,Prod.fst,Prod.snd] at he
      split_ifs at he <;> simp at he ⊢ <;> omega
    · rintro ⟨a,b,c⟩ hp
      simp [APs] at hp
      have hdiv : a/2<c/2 := by omega
      by_cases h : a%2=0
      · refine ⟨(a/2,c/2), ?_, ?_⟩
        · simp [mem_offDiag]; omega
        · simp [enc,hdiv]; omega
      · refine ⟨(c/2,a/2), ?_, ?_⟩
        · simp [mem_offDiag]; omega
        · simp [enc,show ¬ c/2<a/2 by omega]; omega
  rw [← he,offDiag_card,card_range,Nat.mul_sub,mul_one]

theorem total (m : ℕ) : ((range (2*m)).powersetCard 3).card = (2*m).choose 3 := by
  simp [card_powersetCard]

theorem solution (m : ℕ) (hm : 2≤m) :
    ((APs m).card : ℚ) / (((range (2*m)).powersetCard 3).card : ℚ) =
      3/(2*(2*(m:ℚ)-1)) := by
  rw [count,total]
  have hchoose : ((2*m).choose 3 : ℚ) = (2*(m:ℚ))*(2*(m:ℚ)-1)*(2*(m:ℚ)-2)/6 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (2*m) 3
    norm_num [Nat.descFactorial_succ] at h
    have h1 : 1≤2*m := by omega
    have h2 : 2≤2*m := by omega
    have hr := congrArg (fun k : ℕ => (k:ℚ)) h
    push_cast [Nat.cast_sub h1,Nat.cast_sub h2] at hr
    rw [show Nat.factorial 3=6 by decide] at hr
    norm_num at hr
    nlinarith
  push_cast [Nat.cast_sub (show 1≤m by omega)]
  rw [hchoose]
  have hmp : 1<(m:ℚ) := by exact_mod_cast (show 1<m by omega)
  have hm0 : (m:ℚ)≠0 := by linarith
  have hd1 : (2*(m:ℚ)-1)≠0 := by linarith
  have hd2 : (2*(m:ℚ)-2)≠0 := by linarith
  field_simp [hm0,hd1,hd2]; ring
end LeanMathProofs.Range0151_0200.N0159
#print axioms LeanMathProofs.Range0151_0200.N0159.count
#print axioms LeanMathProofs.Range0151_0200.N0159.total
#print axioms LeanMathProofs.Range0151_0200.N0159.solution
