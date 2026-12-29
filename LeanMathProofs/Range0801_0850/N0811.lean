import Mathlib.Tactic
/-! CMS COMC 2015 B4, p.4. https://cms.math.ca/wp-content/uploads/2024/06/comc2015-official-solutions-en.pdf#page=4
For barn populations a,b, unordered cross-barn pairs number ab, all pairs (a+b)(a+b−1)/2. Half probability is precisely 4ab=n(n−1). -/
namespace LeanMathProofs.Range0801_0850.N0811
def Possible (n : ℤ) : Prop :=
  2000 ≤ n ∧ n ≤ 2100 ∧ ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ a+b=n ∧ 4*a*b=n*(n-1)
theorem classification (n : ℤ) : Possible n ↔ n=2025 := by
  constructor
  · rintro ⟨hn0,hn1,a,b,ha,hb,hs,hp⟩
    have he : (a-b)^2=n := by nlinarith [congrArg (fun x : ℤ => x^2) hs]
    let d := a-b
    have hsq : d^2=n := he
    have hlo : d ≥ -45 := by
      by_contra! h
      have h' : d ≤ -46 := by omega
      nlinarith [mul_nonneg (show 0 ≤ -46-d by omega) (show 0 ≤ -46-d by omega)]
    have hhi : d ≤ 45 := by
      by_contra! h
      have h' : 46 ≤ d := by omega
      nlinarith [mul_nonneg (show 0 ≤ d-46 by omega) (show 0 ≤ d-46 by omega)]
    by_cases hdp : 0 ≤ d
    · have d45 : d=45 := by
        by_contra h
        have h44 : d ≤ 44 := by omega
        nlinarith [mul_nonneg hdp (show 0 ≤ 44-d by omega)]
      norm_num [d45] at hsq
      omega
    · have d45 : d= -45 := by
        by_contra h
        have h44 : -44 ≤ d := by omega
        nlinarith [mul_nonneg (show 0 ≤ -d by omega) (show 0 ≤ 44+d by omega)]
      norm_num [d45] at hsq
      omega
  · rintro rfl
    exact ⟨by norm_num,by norm_num,1035,990,by norm_num,by norm_num,by norm_num,by norm_num⟩
#print axioms classification
end LeanMathProofs.Range0801_0850.N0811
