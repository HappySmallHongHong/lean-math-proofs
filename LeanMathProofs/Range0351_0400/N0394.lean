import Mathlib.Tactic
namespace LeanMathProofs.Range0351_0400.N0394
theorem solution (x y u v : ℤ)
    (hne : x^2+y≠x+y^2)
    (h1 : x^2+y=u^2+v) (h2 : x+y^2=u+v^2) : x=u∧y=v := by
  by_cases hx : x=u
  · exact ⟨hx,by rw [hx] at h1; linarith⟩
  · have ha : (x-u)*(x+u)=v-y := by nlinarith
    have hb : (y-v)*(y+v)=u-x := by nlinarith
    have hh : (x-u)*((x+u)*(y+v)-1)=0 := by
      linear_combination (y+v)*ha-hb
    have hprod : (x+u)*(y+v)=1 := by
      rcases mul_eq_zero.mp hh with hh|hh
      · exact False.elim (hx (sub_eq_zero.mp hh))
      · linarith
    have hcases : (x+u=1∧y+v=1)∨(x+u= -1∧y+v= -1) := by
      let a:=x+u
      let b:=y+v
      have hab : a*b=1 := hprod
      have ha0 : a≠0 := by intro h; simp [h] at hab
      have hb0 : b≠0 := by intro h; simp [h] at hab
      have ha' : a=x+u := rfl
      have hb' : b=y+v := rfl
      rcases lt_or_gt_of_ne ha0 with ha|ha <;> rcases lt_or_gt_of_ne hb0 with hb|hb
      · have h3 := mul_le_mul_of_nonneg_left (show 1≤ -a by omega) (show 0≤ -b by omega)
        have h4 := mul_le_mul_of_nonneg_left (show 1≤ -b by omega) (show 0≤ -a by omega)
        have h3' : -b≤1 := by nlinarith only [h3,hab]
        have h4' : -a≤1 := by nlinarith only [h4,hab]
        omega
      · have h3 := mul_nonpos_of_nonpos_of_nonneg (show a≤0 by omega) (show 0≤b by omega)
        omega
      · have h3 := mul_nonpos_of_nonneg_of_nonpos (show 0≤a by omega) (show b≤0 by omega)
        omega
      · have h3 := mul_le_mul_of_nonneg_left (show 1≤a by omega) (show 0≤b by omega)
        have h4 := mul_le_mul_of_nonneg_left (show 1≤b by omega) (show 0≤a by omega)
        have h3' : b≤1 := by nlinarith only [h3,hab]
        have h4' : a≤1 := by nlinarith only [h4,hab]
        omega
    exfalso
    apply hne
    rcases hcases with ⟨hxu,hyv⟩|⟨hxu,hyv⟩
    · rw [hxu] at ha
      have hxy : x+y=1 := by linarith
      have he : (x-y)*(x+y-1)=0 := by rw [hxy]; ring
      nlinarith only [he]
    · rw [hxu] at ha
      have hxy : x=y := by linarith
      rw [hxy]; ring
#print axioms solution
end LeanMathProofs.Range0351_0400.N0394
