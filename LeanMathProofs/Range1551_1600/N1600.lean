import Mathlib

namespace LeanMathProofs.Range1551_1600.N1600

theorem unique (a b c : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h : (a:ℚ)+1/((b:ℚ)+1/(c:ℚ))=90/11) :
    a=8 ∧ b=5 ∧ c=2 := by
  have bpos : (0:ℚ)<b := by exact_mod_cast hb
  have cpos : (0:ℚ)<c := by exact_mod_cast hc
  have bs : (1:ℚ)≤b := by exact_mod_cast hb
  have cs : (1:ℚ)≤c := by exact_mod_cast hc
  have cp0 : (0:ℚ)<1/(c:ℚ) := by positivity
  have denom : (1:ℚ)<(b:ℚ)+1/(c:ℚ) := by linarith
  have qpos : (0:ℚ)<1/((b:ℚ)+1/(c:ℚ)) := by positivity
  have qlt : (1:ℚ)/((b:ℚ)+1/(c:ℚ))<1 := (div_lt_iff₀ (by positivity)).2 (by linarith)
  have alow : (7:ℚ)<a := by linarith
  have ahigh : (a:ℚ)<9 := by linarith
  have aln : 7<a := by exact_mod_cast alow
  have ahn : a<9 := by exact_mod_cast ahigh
  have hae : a=8 := by omega
  subst a
  have hinv : (1:ℚ)/((b:ℚ)+1/(c:ℚ))=2/11 := by linarith
  have heq : (b:ℚ)+1/(c:ℚ)=11/2 := by
    field_simp at hinv ⊢
    linarith
  have cz : (1:ℚ)/(c:ℚ)≤1 := (div_le_iff₀ cpos).2 (by simpa using cs)
  have cp : (0:ℚ)<1/(c:ℚ) := by positivity
  have bl : (4:ℚ)<b := by linarith
  have bh : (b:ℚ)<6 := by linarith
  have bln : 4<b := by exact_mod_cast bl
  have bhn : b<6 := by exact_mod_cast bh
  have be : b=5 := by omega
  subst b
  have hhalf : (1:ℚ)/(c:ℚ)=1/2 := by linarith
  field_simp at hhalf
  have ce : c=2 := by exact_mod_cast (show (c:ℚ)=2 by linarith)
  exact ⟨rfl,rfl,ce⟩

theorem witness : (8:ℚ)+1/(5+1/2)=90/11 ∧ 8+5+2=15 := by norm_num

#print axioms unique
#print axioms witness

end LeanMathProofs.Range1551_1600.N1600
