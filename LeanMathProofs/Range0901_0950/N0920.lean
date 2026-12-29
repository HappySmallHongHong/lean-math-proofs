import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! Moulin–Shenker serial cost sharing, homogeneous one-output case,
as presented in Cyril Téjédo and Michel Truchon (2001), Serial Cost Sharing in Multidimensional Contexts, pp.1–2 (PDF pp.4–5):
https://gredi.recherche.usherbrooke.ca/wpapers/01_07_ct.pdf#page=5
Two agents, nonnegative demands, a common monotone cost C with C(0)=0.
Budget balance, nonnegative shares, Equal Treatment of Equals, and
Independence of Larger Demands. We prove the full two-agent characterization
and verify a model for every admissible cost, not the general n-agent result.
-/
namespace LeanMathProofs.Range0901_0950.N0920
structure Cost where
  c : ℝ→ℝ
  zero : c 0=0
  mono : ∀ a b, 0≤a → a≤b → c a≤c b

structure Rule (C : Cost) where
  first : ℝ→ℝ→ℝ
  second : ℝ→ℝ→ℝ
  nonneg : ∀ a b, 0≤a → 0≤b → 0≤first a b ∧ 0≤second a b
  budget : ∀ a b, 0≤a → 0≤b → first a b+second a b=C.c (a+b)
  equal : ∀ a, 0≤a → first a a=second a a
  independentFirst : ∀ a b d, 0≤a → a≤b → a≤d → first a b=first a d
  independentSecond : ∀ a b d, 0≤b → b≤a → b≤d → second a b=second d b

theorem ordered (C : Cost) (R : Rule C) (a b : ℝ) (ha : 0≤a) (hab : a≤b) :
    R.first a b=C.c (a+a)/2 ∧ R.second a b=C.c (a+b)-C.c (a+a)/2 := by
  have h := R.independentFirst a b a ha hab le_rfl
  have hEq := R.equal a ha
  have hBal := R.budget a a ha ha
  have hBal' := R.budget a b ha (le_trans ha hab)
  exact ⟨by linarith,by linarith⟩

theorem reversed (C : Cost) (R : Rule C) (a b : ℝ) (hb : 0≤b) (hba : b≤a) :
    R.first a b=C.c (a+b)-C.c (b+b)/2 ∧ R.second a b=C.c (b+b)/2 := by
  have h := R.independentSecond a b b hb hba le_rfl
  have hEq := R.equal b hb
  have hBal := R.budget b b hb hb
  have hBal' := R.budget a b (le_trans hb hba) hb
  exact ⟨by linarith,by linarith⟩

noncomputable def model (C : Cost) : Rule C where
  first a b := if a≤b then C.c (a+a)/2 else C.c (a+b)-C.c (b+b)/2
  second a b := if a≤b then C.c (a+b)-C.c (a+a)/2 else C.c (b+b)/2
  nonneg := by
    intro a b ha hb
    by_cases h : a≤b
    · simp only [if_pos h]
      have h0 := C.mono 0 (a+a) le_rfl (by linarith)
      rw [C.zero] at h0
      have h1 := C.mono (a+a) (a+b) (by linarith) (by linarith)
      exact ⟨by linarith,by linarith⟩
    · simp only [if_neg h]
      have h0 := C.mono 0 (b+b) le_rfl (by linarith)
      rw [C.zero] at h0
      have h1 := C.mono (b+b) (a+b) (by linarith) (by linarith)
      exact ⟨by linarith,by linarith⟩
  budget := by intro a b ha hb; split <;> simp_all
  equal := by intro a ha; simp; linarith
  independentFirst := by intro a b d ha hb hd; simp [hb,hd]
  independentSecond := by
    intro a b d hb hba hbd
    rcases lt_or_eq_of_le hba with h|rfl
    · rcases lt_or_eq_of_le hbd with h'|rfl
      · simp [not_le.mpr h,not_le.mpr h']
      · simp [not_le.mpr h]; linarith
    · rcases lt_or_eq_of_le hbd with h'|rfl
      · simp [not_le.mpr h']; linarith
      · rfl

noncomputable def linearCost : Cost := ⟨id,rfl,by intro a b _ h; exact h⟩
theorem concrete : (model linearCost).first 2 5=2 ∧ (model linearCost).second 2 5=5 := by
  norm_num [model,linearCost]
#print axioms ordered
#print axioms reversed
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0901_0950.N0920
