import Mathlib.Tactic
namespace LeanMathProofs.Range0251_0300.N0275
theorem solution (r p : ℤ) :
    r^2-r*(p+6)+p^2+5*p+6=0 ↔
      (r=0∧p= -3)∨(r=0∧p= -2)∨(r=3∧p= -3)∨(r=3∧p=1)∨(r=4∧p= -2)∨(r=4∧p=1) := by
  constructor
  · intro h
    have hdisc : (2*r-p-6)^2+3*p^2+8*p=12 := by nlinarith
    have hp1 : -4≤p := by
      by_contra! hh
      nlinarith [sq_nonneg (2*r-p-6),mul_nonneg (show 0≤ -p-5 by omega) (show 0≤ -3*p+7 by omega)]
    have hp2 : p≤2 := by
      by_contra! hh
      nlinarith [sq_nonneg (2*r-p-6),mul_nonneg (show 0≤p-3 by omega) (show 0≤3*p+17 by omega)]
    have hr : -10≤r ∧ r≤10 := by
      constructor
      · by_contra hn
        have hneg : r≤ -11 := by omega
        have hh := mul_nonneg (show 0≤ -r-11 by omega) (show 0≤ -r+11 by omega)
        have hh2 := mul_nonneg (show 0≤ -r by omega) (show 0≤p+6 by omega)
        nlinarith [sq_nonneg (2*p+5)]
      · by_contra hn
        have hpos : 11≤r := by omega
        have hh := mul_nonneg (show 0≤r-11 by omega) (show 0≤r+3 by omega)
        have hh2 := mul_nonneg (show 0≤r by omega) (show 0≤2-p by omega)
        nlinarith [sq_nonneg (2*p+5)]
    obtain ⟨hr1,hr2⟩ := hr
    interval_cases p <;> interval_cases r <;> norm_num at h ⊢
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num
#print axioms solution
end LeanMathProofs.Range0251_0300.N0275
