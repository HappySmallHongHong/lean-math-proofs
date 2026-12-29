import Mathlib.Tactic
/-! CMS COMC 2022 A2, official solutions p.2.
https://cms.math.ca/wp-content/uploads/2023/01/COMC2022-official-solutions-en.pdf#page=2
Six-digit decimal palindrome divisible by 12: least value 210012. -/
namespace LeanMathProofs.Range0901_0950.N0931
def pal (a b c : ℕ) : ℕ := 100001*a+10010*b+1100*c
def valid (a b c : ℕ) : Prop := 1≤a ∧ a≤9 ∧ b≤9 ∧ c≤9 ∧ 12 ∣ pal a b c
theorem minimum : valid 2 1 0 ∧ pal 2 1 0 = 210012 ∧
    ∀ a b c, valid a b c → 210012 ≤ pal a b c := by
  refine ⟨by norm_num [valid,pal], rfl, ?_⟩
  intro a b c h
  obtain ⟨ha,hA,hb,hc,hdiv⟩ := h
  have h4 : 4 ∣ pal a b c := dvd_trans (by decide : 4 ∣ 12) hdiv
  have hm := Nat.dvd_iff_mod_eq_zero.mp h4
  unfold pal at hm ⊢
  have hsmall : (a + 2*b)%4 = 0 := by omega
  clear hm hdiv h4
  omega
#print axioms minimum
end LeanMathProofs.Range0901_0950.N0931
