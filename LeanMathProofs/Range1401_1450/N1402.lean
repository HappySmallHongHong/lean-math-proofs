import Mathlib.Tactic
/-! Zenga (2007) inequality curve I(p)=1−lower mean / upper mean.
Three ordered, equally weighted nonnegative observations a≤b≤c,
c>0. Two nonempty rank splits p=1/3 and p=2/3.
Not a claim concerning the integrated synthetic index. -/
namespace LeanMathProofs.Range1401_1450.N1402
noncomputable def split1 (a b c : ℝ) := 1-2*a/(b+c)
noncomputable def split2 (a b c : ℝ) := 1-(a+b)/(2*c)

theorem point_range {a b c : ℝ} (ha : 0≤a) (hab : a≤b) (hbc : b≤c) (hc : 0<c) :
    0≤split1 a b c ∧ split1 a b c≤1 ∧ 0≤split2 a b c ∧ split2 a b c≤1 := by
  have hb : 0≤b := le_trans ha hab
  have h₁ : 0<b+c := by positivity
  have h₂ : 0<2*c := by positivity
  have h₃ : 0≤2*a/(b+c) := by positivity
  have h₄ : 0≤(a+b)/(2*c) := by positivity
  have h₅ : 2*a/(b+c)≤1 := (div_le_iff₀ h₁).2 (by linarith)
  have h₆ : (a+b)/(2*c)≤1 := (div_le_iff₀ h₂).2 (by linarith)
  unfold split1 split2
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem translation_exact {a b c t : ℝ} (hb : 0≤b) (hc : 0<c) (ht : 0≤t) :
    split1 a b c-split1 (a+t) (b+t) (c+t)=
      2*t*(b+c-2*a)/((b+c)*(b+c+2*t)) ∧
    split2 a b c-split2 (a+t) (b+t) (c+t)=
      t*(2*c-a-b)/(2*c*(c+t)) := by
  have h₁ : 0<b+c := by positivity
  have h₂ : 0<b+c+2*t := by positivity
  have h₃ : 0<b+t+(c+t) := by positivity
  have h₄ : 0<c+t := by positivity
  unfold split1 split2
  constructor <;> field_simp <;> ring

theorem common_translation_reduces {a b c t : ℝ} (ha : 0≤a) (hab : a≤b) (hbc : b≤c)
    (hac : a<c) (ht : 0<t) :
    split1 (a+t) (b+t) (c+t)<split1 a b c ∧
    split2 (a+t) (b+t) (c+t)<split2 a b c := by
  have hc : 0<c := lt_of_le_of_lt ha hac
  have hb : 0≤b := le_trans ha hab
  obtain ⟨h₁,h₂⟩ := translation_exact (a:=a) hb hc ht.le
  have hp₁ : 0<b+c-2*a := by linarith
  have hp₂ : 0<2*c-a-b := by linarith
  have h₃ : 0<2*t*(b+c-2*a)/((b+c)*(b+c+2*t)) := by positivity
  have h₄ : 0<t*(2*c-a-b)/(2*c*(c+t)) := by positivity
  exact ⟨by linarith,by linarith⟩

theorem witness : split1 1 2 3=3/5 ∧ split2 1 2 3=1/2 ∧
    split1 2 3 4=3/7 ∧ split2 2 3 4=3/8 := by norm_num [split1,split2]
#print axioms point_range
#print axioms translation_exact
#print axioms common_translation_reduces
#print axioms witness
end LeanMathProofs.Range1401_1450.N1402
