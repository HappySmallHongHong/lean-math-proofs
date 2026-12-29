import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/-!
# CIMC 2022 B2(c)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2022/2022CIMC.html
For integers 100≤m<n, the lines 2mx+y=4m and 7nx+4y=28n have
axis intercepts P=(0,4m), Q=(2,0), S=(0,7n), R=(4,0).
The two axis triangles are nested, so PQRS has area 14n-4m.
Two distinct possible pairs giving area 2022 are exhibited.
-/
namespace LeanMathProofs.Range0301_0350.N0338
def Config (m n : ℤ) : Prop :=
  100≤m ∧ m<n ∧ ((2:ℝ)*(4*(m:ℝ)))/2+2022=((4:ℝ)*(7*(n:ℝ)))/2
theorem criterion (m n : ℤ) :
    Config m n ↔ 100≤m ∧ m<n ∧ 7*n-2*m=1011 := by
  constructor
  · rintro ⟨hm,hn,he⟩
    have he' : 7*(n:ℝ)-2*(m:ℝ)=1011 := by linarith
    exact ⟨hm,hn,by exact_mod_cast he'⟩
  · rintro ⟨hm,hn,he⟩
    have he' : 7*(n:ℝ)-2*(m:ℝ)=1011 := by exact_mod_cast he
    exact ⟨hm,hn,by linarith⟩
theorem two_pairs : Config 100 173 ∧ Config 107 175 ∧ (100:ℤ)≠107 := by
  norm_num [Config]
#print axioms criterion
#print axioms two_pairs
end LeanMathProofs.Range0301_0350.N0338
