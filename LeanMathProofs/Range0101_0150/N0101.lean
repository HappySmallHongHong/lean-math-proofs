import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

namespace LeanMathProofs.Range0101_0150.N0101
-- Interior cubes + edge-only cubes - face-interior cubes.
-- A thickness-one block must account for its two opposing painted faces.
def paintedExpr (m n r : ℤ) : ℤ :=
  if m=1 then (n-2)*(r-2)
  else (m-4)*(n-4)*(r-4)+8

private theorem thin (x y : ℤ) (hx : 0<x) (hy : x<y) (h : x*y=1991) :
    (x=1 ∧ y=1991) ∨ (x=11 ∧ y=181) := by
  have hs : x*x≤x*y := mul_le_mul_of_nonneg_left hy.le hx.le
  have h44 : x≤44 := by
    by_contra hh
    have hm := mul_nonneg (show 0≤x-45 by omega) (show 0≤x+45 by omega)
    nlinarith
  have hd : x ∣ (1991:ℤ) := ⟨y,h.symm⟩
  interval_cases x <;> norm_num at hd h ⊢ <;> omega

private theorem thick (x y z : ℤ) (hx : 0<x) (hy : x<y) (hz : y<z)
    (h : x*y*z=1983) : x=1 ∧ y=3 ∧ z=661 := by
  have hxy : x*y≥1 := by
    have hh := mul_le_mul (show 1≤x by omega) (show 1≤y by omega) (by norm_num) hx.le
    norm_num at hh; omega
  have hs : x*x*x≤x*y*z := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left hy.le hx.le) (show x≤z by omega)
      hx.le (by positivity)
  have hx12 : x≤12 := by
    by_contra hbad
    have h13 : 13≤x := by omega
    have h1 := mul_le_mul h13 h13 (by norm_num : 0≤(13:ℤ)) hx.le
    have h2 := mul_le_mul h1 h13 (by norm_num : 0≤(13:ℤ)) (by positivity : 0≤x*x)
    norm_num at h2
    omega
  have hd : x ∣ (1983:ℤ) := ⟨y*z,by rw [← mul_assoc]; exact h.symm⟩
  have hxc : x=1 ∨ x=3 := by interval_cases x <;> norm_num at hd ⊢
  rcases hxc with rfl|rfl
  · norm_num at h
    have hsq := mul_le_mul_of_nonneg_left hz.le (show 0≤y by omega)
    have hy44 : y≤44 := by
      by_contra hbad
      have hm := mul_nonneg (show 0≤y-45 by omega) (show 0≤y+45 by omega)
      nlinarith
    have hd : y ∣ (1983:ℤ) := ⟨z,h.symm⟩
    interval_cases y <;> norm_num at hd h ⊢ ; omega
  · have hnew : y*z=661 := by nlinarith
    have hsq := mul_le_mul_of_nonneg_left hz.le (show 0≤y by omega)
    have hy25 : y≤25 := by
      by_contra hbad
      have hm := mul_nonneg (show 0≤y-26 by omega) (show 0≤y+26 by omega)
      nlinarith
    have hd : y ∣ (661:ℤ) := ⟨z,hnew.symm⟩
    interval_cases y <;> norm_num at hd

theorem solution (m n r : ℤ) (hm : 0<m) (hn : m<n) (hr : n<r) :
    paintedExpr m n r=1991 ↔
    (m=1 ∧ n=3 ∧ r=1993) ∨ (m=1 ∧ n=13 ∧ r=183) ∨ (m=5 ∧ n=7 ∧ r=665) := by
  constructor
  · intro h
    unfold paintedExpr at h
    split_ifs at h with h1
    · subst m
      have hn3 : 2<n := by
        by_contra hh
        have he : n=2 := by omega
        subst n
        norm_num at h
      have hh := thin (n-2) (r-2) (by omega) (by omega) h
      omega
    · have hh : (m-4)*(n-4)*(r-4)=1983 := by omega
      have hm5 : 4<m := by
        by_contra hbad
        have he : m=2 ∨ m=3 ∨ m=4 := by omega
        rcases he with rfl|rfl|rfl
        · have hE : (2:ℤ) ∣ 1983 := ⟨-(n-4)*(r-4), by nlinarith⟩
          norm_num at hE
        · have hn4 : 4≤n := by omega
          have hn0 := mul_nonneg (show 0≤n-4 by omega) (show 0≤r-4 by omega)
          nlinarith
        · norm_num at hh
      have hs := thick (m-4) (n-4) (r-4) (by omega) (by omega) (by omega) hh
      omega
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> decide
end LeanMathProofs.Range0101_0150.N0101
#print axioms LeanMathProofs.Range0101_0150.N0101.solution
