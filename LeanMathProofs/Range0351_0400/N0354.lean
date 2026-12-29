import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
namespace LeanMathProofs.Range0351_0400.N0354
-- b counts the original blue sweets; h is exactly half the blue sweets.
def Valid (r b h : ℕ) : Prop :=
  2≤r ∧ b=2*h ∧ 0<r+b ∧ 0<r-2+h ∧
  (r:ℚ)/((r:ℚ)+b)=4/11 ∧
  ((r:ℚ)-2)/((r:ℚ)-2+h)=1/2
theorem solution (r b h : ℕ) (hv : Valid r b h) : r=16∧b=28∧h=14 := by
  obtain ⟨hr,hb,hpos,hpos',h₁,h₂⟩ := hv
  have hq : (r:ℚ)+b≠0 := by exact_mod_cast (show r+b≠0 by omega)
  have hq' : (r:ℚ)-2+h≠0 := by
    have ht : (r-2+h:ℕ) ≠ 0 := by omega
    exact_mod_cast ht
  field_simp at h₁ h₂
  have hb' : (b:ℚ)=2*h := by exact_mod_cast hb
  have hr' : (r:ℚ)=16 := by linarith
  have hb'' : (b:ℚ)=28 := by linarith
  have hh' : (h:ℚ)=14 := by linarith
  exact ⟨by exact_mod_cast hr',by exact_mod_cast hb'',by exact_mod_cast hh'⟩
theorem total (r b h : ℕ) (hv : Valid r b h) : r+b=44 := by
  obtain ⟨rfl,rfl,rfl⟩ := solution r b h hv
  decide
theorem attained : Valid 16 28 14 := by norm_num [Valid]
end LeanMathProofs.Range0351_0400.N0354
#print axioms LeanMathProofs.Range0351_0400.N0354.solution
#print axioms LeanMathProofs.Range0351_0400.N0354.total
#print axioms LeanMathProofs.Range0351_0400.N0354.attained
