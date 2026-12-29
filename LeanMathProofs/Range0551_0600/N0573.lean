import Mathlib.Data.Rat.Defs
import Mathlib.Tactic
namespace LeanMathProofs.Range0551_0600.N0573
open scoped BigOperators
/-- Zero-based list of four-digit palindromes in ascending order. -/
def pal (i : ℕ) : ℕ := 1001*(i/10+1)+110*(i%10)
def isPal (n : ℕ) : Prop :=
  ∃ a b : ℕ, 1≤a ∧ a≤9 ∧ b<10 ∧ n=1000*a+100*b+10*b+a
theorem coverage (n : ℕ) : isPal n ↔ ∃ i < 90, pal i=n := by
  constructor
  · rintro ⟨a,b,ha,hA,hb,rfl⟩
    refine ⟨10*(a-1)+b,by omega,?_⟩
    unfold pal
    have hd : (10*(a-1)+b)/10=a-1 := by omega
    have hm : (10*(a-1)+b)%10=b := by omega
    rw [hd,hm]
    omega
  · rintro ⟨i,hi,rfl⟩
    refine ⟨i/10+1,i%10,by omega,by omega,by omega,?_⟩
    unfold pal
    omega
theorem sorted (i j : ℕ) (hi : i<j) : pal i < pal j := by
  unfold pal
  omega
def palindromes : Finset ℕ := (Finset.range 90).image pal
theorem mem_palindromes (n : ℕ) : n ∈ palindromes ↔ isPal n := by
  rw [coverage]
  simp [palindromes]
theorem count_palindromes : palindromes.card=90 := by
  have hi : Function.Injective pal := by
    intro i j h
    rcases lt_trichotomy i j with hl | he | hg
    · exact False.elim ((ne_of_lt (sorted i j hl)) h)
    · exact he
    · exact False.elim ((ne_of_lt (sorted j i hg)) h.symm)
  rw [palindromes,Finset.card_image_of_injective _ hi,Finset.card_range]
def gap (i : ℕ) : ℕ := pal (i+1)-pal i
theorem gap_formula (i : ℕ) : gap i = if i%10=9 then 11 else 110 := by
  unfold gap pal
  split <;> omega
theorem solution :
    pal 7=1771 ∧ pal 8=1881 ∧
    (∀ g : ℕ, (∃ i<89, gap i=g) ↔ g=110 ∨ g=11) ∧
    palindromes.card=90 ∧
    (∑ i ∈ Finset.range 89, (gap i : ℚ))/89=8998/89 := by
  refine ⟨by decide,by decide,?_,count_palindromes,?_⟩
  · intro g
    constructor
    · rintro ⟨i,_,rfl⟩
      rw [gap_formula]
      split <;> simp
    · rintro (rfl|rfl)
      · exact ⟨0,by decide,by decide⟩
      · exact ⟨9,by decide,by decide⟩
  · have hmono : Monotone pal := by
      intro a b hab
      rcases hab.eq_or_lt with rfl|hh
      · exact le_rfl
      · exact (sorted a b hh).le
    have ht : (∑ i ∈ Finset.range 89, gap i)=8998 := by
      unfold gap
      rw [Finset.sum_range_tsub hmono]
      decide
    have hq : (∑ i ∈ Finset.range 89, (gap i : ℚ))=8998 := by
      exact_mod_cast ht
    rw [hq]
#print axioms mem_palindromes
#print axioms coverage
#print axioms sorted
#print axioms solution
end LeanMathProofs.Range0551_0600.N0573
