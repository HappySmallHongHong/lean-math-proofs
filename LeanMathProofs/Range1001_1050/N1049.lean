import Mathlib.Tactic
/-! CMS COMC 2011 C2, official problem p.3.
https://cms.math.ca/wp-content/uploads/2024/06/comc2011-official-solutions-en.pdf#page=3
Model TRUE as 1, FALSE as 0, numbered 0..99. -/
namespace LeanMathProofs.Range1001_1050.N1049
open Finset
open scoped BigOperators
def pattern (i:ℕ) : ℕ := if i%5=0 ∨ i%5=4 then 0 else 1
theorem answers (a:ℕ→ℕ)
    (hb:∀ i<100,a i≤1)
    (hw:∀ i≤95,a i+a (i+1)+a (i+2)+a (i+3)+a (i+4)=3)
    (hfirst:a 0=0) (hlast:a 99=0) : ∀ i<100,a i=pattern i := by
  have hper (i:ℕ) (hi:i+5<100) : a (i+5)=a i := by
    have h1:=hw i (by omega)
    have h2:=hw (i+1) (by omega)
    have e2 : i+1+1=i+2 := by omega
    have e3 : i+1+2=i+3 := by omega
    have e4 : i+1+3=i+4 := by omega
    have e5 : i+1+4=i+5 := by omega
    rw [e2,e3,e4,e5] at h2
    omega
  have hm (i:ℕ) (hi:i<100) : a i=a (i%5) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases h:i<5
      · rw [Nat.mod_eq_of_lt h]
      · have h5 : i-5+5=i := by omega
        have hh := hper (i-5) (by omega)
        rw [h5] at hh
        rw [hh,ih (i-5) (by omega) (by omega)]
        congr 1
        omega
  have h4 : a 4=0 := by
    have he:=hm 99 (by decide)
    norm_num at he
    omega
  have h0 := hw 0 (by decide)
  norm_num at h0
  have hb1:=hb 1 (by decide)
  have hb2:=hb 2 (by decide)
  have hb3:=hb 3 (by decide)
  have h1 : a 1=1 := by omega
  have h2 : a 2=1 := by omega
  have h3 : a 3=1 := by omega
  intro i hi
  rw [hm i hi]
  unfold pattern
  have hh : i%5=0 ∨ i%5=1 ∨ i%5=2 ∨ i%5=3 ∨ i%5=4 := by omega
  rcases hh with hh|hh|hh|hh|hh <;> simp [hh,hfirst,h1,h2,h3,h4]
theorem part_a_b (a:ℕ→ℕ)
    (hb:∀ i<100,a i≤1)
    (hw:∀ i≤95,a i+a (i+1)+a (i+2)+a (i+3)+a (i+4)=3)
    (hfirst:a 0=0) (hlast:a 99=0) :
    (∑ i∈range 100,a i)=60 ∧ a 5=0 := by
  have h := answers a hb hw hfirst hlast
  have hsum : (∑ i∈range 100,a i)=∑ i∈range 100,pattern i := by
    apply sum_congr rfl
    intro i hi
    exact h i (mem_range.mp hi)
  refine ⟨hsum.trans ?_,by rw [h 5 (by decide)]; decide⟩
  decide
theorem pattern_witness :
    (∀ i<100,pattern i≤1) ∧
    (∀ i≤95,pattern i+pattern (i+1)+pattern (i+2)+pattern (i+3)+pattern (i+4)=3) ∧
    pattern 0=0 ∧ pattern 99=0 := by
  refine ⟨?_,?_,by decide,by decide⟩
  · intro i _
    unfold pattern
    split <;> omega
  · intro i _
    unfold pattern
    split <;> split <;> split <;> split <;> split <;> omega
#print axioms pattern_witness
#print axioms answers
#print axioms part_a_b
end LeanMathProofs.Range1001_1050.N1049
