import Mathlib.Tactic
/-! Holshouser/Reiter, A Fraction Problem, Math. Competitions 30(1) (2017),
§12 P5 p42, https://www.wfnmc.org/Journal%202017%201.pdf#page=47 .
First session Bart 5/11, Lisa 3/7; strict reversal overall despite Bart
winning both sessions. Exact feasibility for arbitrary second-session counts.
-/
namespace LeanMathProofs.Range1051_1100.N1090
def Fits (a b c d : ℕ) : Prop :=
  0<b ∧ 0<d ∧ a≤b ∧ c≤d ∧ c*b<a*d ∧ (5+a)*(7+d)<(3+c)*(11+b)

theorem first_session : (3:ℚ)/7<5/11 := by norm_num

theorem criterion (a b c d : ℕ) (hb : 0<b) (hd : 0<d)
    (hab : a≤b) (hcd : c≤d) :
    Fits a b c d ↔ ((c:ℚ)/d<(a:ℚ)/b ∧ (5+a:ℚ)/(11+b)<(3+c:ℚ)/(7+d)) := by
  unfold Fits
  have hb' : 0<(b:ℚ) := by exact_mod_cast hb
  have hd' : 0<(d:ℚ) := by exact_mod_cast hd
  rw [div_lt_div_iff₀ hd' hb',div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · rintro ⟨_,_,_,_,h1,h2⟩; exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
  · intro ⟨h1,h2⟩; exact ⟨hb,hd,hab,hcd,by exact_mod_cast h1,by exact_mod_cast h2⟩

theorem exists_reversal : ∃ a b c d, Fits a b c d := by
  exact ⟨1,1,9,10,by unfold Fits; decide⟩
#print axioms first_session
#print axioms criterion
#print axioms exists_reversal
end LeanMathProofs.Range1051_1100.N1090
