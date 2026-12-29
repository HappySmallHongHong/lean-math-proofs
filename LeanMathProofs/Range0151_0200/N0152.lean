import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.Ring.Abs

/-! Crux 51(8), MA312, proposed Neculai Stanciu. -/
namespace LeanMathProofs.Range0151_0200.N0152

def P (x : ℤ) := 1+x+x^2+x^3+x^4

private theorem fourth_mono {a b : ℤ} (ha : 0≤a) (hab : a≤b) : a^4≤b^4 := by
  exact pow_le_pow_left₀ ha hab 4

private theorem no_between (a z : ℤ) (ha : 0≤a) (hl : a^4<z) (hu : z<(a+1)^4) :
    ¬∃ y : ℤ, y^4=z := by
  rintro ⟨y,hy⟩
  have ht : |y|^4=z := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,← pow_mul]
    exact hy
  have h0 := abs_nonneg y
  by_cases hh : |y|≤a
  · have := fourth_mono h0 hh
    omega
  · have hh' : a+1≤|y| := by omega
    have := fourth_mono (show 0≤a+1 by omega) hh'
    omega

theorem solution (x y : ℤ) : P x=y^4 ↔
    (x=0 ∨ x= -1) ∧ (y=1 ∨ y= -1) := by
  constructor
  · intro h
    have hx : x=0 ∨ x= -1 := by
      by_contra hn
      have hc : 1≤x ∨ x≤ -2 := by omega
      rcases hc with hp|hm
      · have h1 : x^4<P x := by
          unfold P
          have h2 := mul_nonneg (show 0≤x by omega) (sq_nonneg x)
          nlinarith [sq_nonneg x]
        have h2 : P x<(x+1)^4 := by
          unfold P
          have h3 := mul_nonneg (show 0≤x by omega) (sq_nonneg x)
          nlinarith [sq_nonneg x]
        exact no_between x (P x) (by omega) h1 h2 ⟨y,h.symm⟩
      · let t := -x
        have ht : 2≤t := by dsimp [t]; omega
        have he : P x = t^4-t^3+t^2-t+1 := by unfold P t; ring
        have h1 : (t-1)^4<P x := by
          rw [he]
          have hh := mul_nonneg (show 0≤t-2 by omega) (sq_nonneg t)
          nlinarith [sq_nonneg (t-2)]
        have h2 : P x<t^4 := by
          rw [he]
          have hh := mul_nonneg (show 0≤t-2 by omega) (sq_nonneg t)
          nlinarith [sq_nonneg (t-2)]
        exact no_between (t-1) (P x) (by omega) h1 (by simpa using h2) ⟨y,h.symm⟩
    refine ⟨hx,?_⟩
    have hy : y^4=1 := by rcases hx with rfl|rfl <;> norm_num [P] at h ⊢ <;> omega
    have ht : |y|^4=1 := by
      rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,← pow_mul]
      exact hy
    have ha : |y|≤1 := by
      by_contra hh
      have h2 : 2≤|y| := by omega
      have h3 := fourth_mono (by norm_num : (0:ℤ)≤2) h2
      norm_num at h3
      omega
    have ⟨hlo,hhi⟩ := abs_le.mp ha
    interval_cases y <;> norm_num at hy ⊢
  · rintro ⟨rfl|rfl,rfl|rfl⟩ <;> decide
end LeanMathProofs.Range0151_0200.N0152
#print axioms LeanMathProofs.Range0151_0200.N0152.solution
